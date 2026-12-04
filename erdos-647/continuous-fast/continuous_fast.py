import argparse
import ctypes as C
import hashlib
import importlib.util
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from sympy import primerange

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))
from continuous import J, M, ROOTS

spec = importlib.util.spec_from_file_location("opencl_binding", PARENT / "zero-family/zero-gpu.py")
cl = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cl)
release_buffer = cl.proto("clReleaseMemObject", cl.I, cl.P)
finish_queue = cl.proto("clFinish", cl.I, cl.P)
PRIMES = np.array(list(primerange(23, 65522)), dtype=np.uint32)
WANTED = sum(1 << j for j in J)


def crt_lanes(low, width, roots, wheel):
    modulus = math.prod(wheel)
    step = M * modulus
    inv = pow(M, -1, modulus)
    domain = np.arange(modulus, dtype=np.int64)
    keep = np.ones(modulus, dtype=bool)
    for p in wheel:
        keep &= ~np.isin(domain % p, [j % p for j in J])
    allowed = domain[keep]
    offsets = []
    for root in roots:
        a = 2520 * root
        t = ((allowed - a) * inv) % modulus
        d = (a + M * t - (low + 1) % step) % step
        offsets.append(d[d < width] if width < step else d)
    offsets = np.sort(np.concatenate(offsets))
    if len(offsets) > 1 and (offsets[1:] == offsets[:-1]).any():
        raise ValueError("CRT lanes overlap")
    return step, offsets.astype(np.uint64)


class Device:
    def __init__(self):
        platform, dev = cl.P(), cl.P()
        cl.safe(cl.getPlatforms(1, C.byref(platform), None))
        cl.safe(cl.getDevices(platform, 4, 1, C.byref(dev), None))
        name = C.create_string_buffer(256)
        cl.safe(cl.getInfo(dev, 0x102B, len(name), name, None))
        self.name = name.value.decode()
        self.ctx = cl.mkCtx(None, 1, C.byref(dev), None, None, C.byref(cl.err))
        cl.safe(cl.err.value)
        self.queue = cl.mkQueue(self.ctx, dev, 0, C.byref(cl.err))
        cl.safe(cl.err.value)
        src = C.c_char_p((HERE / "batch.cl").read_bytes())
        program = cl.mkPrg(self.ctx, 1, C.byref(src), None, C.byref(cl.err))
        cl.safe(cl.err.value)
        if cl.build(program, 1, C.byref(dev), b"-cl-std=CL1.2", None, None):
            log = C.create_string_buffer(16384)
            cl.getLog(program, dev, 0x1183, len(log), log, None)
            raise RuntimeError(log.value.decode())
        self.coarse = cl.mkK(program, b"coarse2d", C.byref(cl.err))
        cl.safe(cl.err.value)
        self.fine = cl.mkK(program, b"fine2d", C.byref(cl.err))
        cl.safe(cl.err.value)
        self.tables = cl.mkK(program, b"lane_tables", C.byref(cl.err))
        cl.safe(cl.err.value)

    def buf(self, arr):
        arr = np.ascontiguousarray(arr, dtype=np.uint32)
        return cl.alloc(self.ctx, arr.nbytes, arr)

    def upload(self, buf, arr):
        arr = np.ascontiguousarray(arr, dtype=np.uint32)
        cl.safe(cl.write(self.queue, buf, 1, 0, arr.nbytes, arr.ctypes.data, 0, None, None))

    def read(self, buf, arr):
        cl.safe(cl.read(self.queue, buf, 1, 0, arr.nbytes, arr.ctypes.data, 0, None, None))

    def launch(self, kernel, n, rows=None):
        grid = ((n + 63) // 64 * 64,) if rows is None else ((n + 63) // 64 * 64, rows)
        dims = len(grid)
        gs = (cl.Z * dims)(*grid)
        ls = (cl.Z * dims)(*([64] + [1] * (dims - 1)))
        cl.safe(cl.run(self.queue, kernel, dims, None, gs, ls, 0, None, None))


def shared_tables(step, wheel):
    primes = [int(p) for p in PRIMES if int(p) not in wheel]
    ds = np.array([p for p in primes if p <= 541], dtype=np.uint64)
    fs = np.array([p for p in primes if p > 541], dtype=np.uint64)
    masks = []
    dense = []
    for pv in ds:
        p = int(pv)
        dense.append((p, (1 << 32) // p, len(masks), 0))
        n = (np.arange(32 * p, dtype=np.uint64) * (step % p)) % p
        valid = ~np.isin(n, np.array([j % p for j in J]))
        bits = np.packbits(valid, bitorder="little").view("<u4")
        masks.extend(bits)
    fine = [(int(p), (1 << 32) // int(p), step % int(p), 0) for p in fs]
    return ds, fs, dense, fine, masks


def search(low, width, roots, wheel, tile, batch_log, device_tables=False):
    if low < 0 or width <= 0 or not 1 <= tile <= 4096 or not 18 <= batch_log <= 31:
        raise ValueError("invalid interval or launch geometry")
    if wheel not in [(23,), (23, 29), (23, 29, 31), (23, 29, 31, 37)]:
        raise ValueError("unsupported wheel")
    started = time.perf_counter()
    step, offsets = crt_lanes(low, width, roots, wheel)
    if not len(offsets):
        return [], dict(lanes=0, seconds=time.perf_counter() - started)
    maxlen = (width - 1 - int(offsets[0])) // step + 1
    if maxlen > (1 << 37) - 32:
        raise ValueError("interval exceeds per-lane coordinate limit; use separate contiguous windows")
    tile = min(tile, len(offsets))
    horizontal = max(32, min(1 << 30, (1 << batch_log) // tile // 32 * 32))
    coarse_cap, fine_cap = (1 << 20 if len(wheel) >= 3 else 1 << 19), 1 << 16
    ds, fs, dense, fine, masks = shared_tables(step, wheel)
    inverse = np.array([pow(32 * step, -1, int(p)) for p in ds], dtype=np.uint64)
    d0 = np.array([(low + 1) % int(p) for p in ds], dtype=np.uint64)
    f0 = np.array([(low + 1) % int(p) for p in fs], dtype=np.uint64)
    gpu = Device()
    dtab, ftab, mtab = gpu.buf(dense), gpu.buf(fine), gpu.buf(masks)
    phasebuf = cl.alloc(gpu.ctx, 4 * tile * len(ds))
    rawbuf = cl.alloc(gpu.ctx, 4 * tile * len(fs))
    lengthbuf = cl.alloc(gpu.ctx, 4 * tile)
    ids = cl.alloc(gpu.ctx, 8 * coarse_cap)
    hits = cl.alloc(gpu.ctx, 8 * fine_cap)
    n1, n2 = cl.alloc(gpu.ctx, 4), cl.alloc(gpu.ctx, 4)
    extra_buffers = []
    if device_tables:
        if ((step-1) >> 32) * 65521 + 2*65521 >= 1 << 32:
            raise ValueError("device table calculation would overflow")
        meta = [(int(p), (1 << 32) // int(p), (1 << 32) % int(p), int(z))
                for p, z in zip(np.concatenate((ds, fs)), np.concatenate((d0, f0)))]
        meta_buf, inv_buf = gpu.buf(meta), gpu.buf(inverse)
        origins = cl.alloc(gpu.ctx, 8 * tile)
        extra_buffers = [meta_buf, inv_buf, origins]
    zero = np.zeros(1, dtype=np.uint32)
    counter = np.empty(1, dtype=np.uint32)
    answer = []
    coarse_total = 0
    kernel0 = time.perf_counter()
    time_tables = time_coarse = time_fine = 0.0
    for i in range(0, len(offsets), tile):
        tick = time.perf_counter()
        off = offsets[i:i + tile]
        rows = len(off)
        whole, leftover = divmod(width, step)
        lengths = np.uint64(whole) + (off < leftover).astype(np.uint64)
        if device_tables:
            gpu.upload(origins, off.astype("<u8").view("<u4"))
            cl.bind(gpu.tables, meta_buf, inv_buf, origins, cl.U(len(ds)), cl.U(len(fs)),
                    phasebuf, rawbuf)
            gpu.launch(gpu.tables, len(ds) + len(fs), rows)
            cl.safe(finish_queue(gpu.queue))
        else:
            gpu.upload(phasebuf, ((off[:, None] % ds + d0) * inverse) % ds)
            gpu.upload(rawbuf, (off[:, None] % fs + f0) % fs)
        time_tables += time.perf_counter() - tick
        for start in range(0, int(lengths.max()), horizontal):
            tick = time.perf_counter()
            span = min(horizontal, int(lengths.max()) - start)
            active = np.minimum(lengths - np.minimum(lengths, start), span)
            words = (span + 31) // 32
            gpu.upload(lengthbuf, active)
            gpu.upload(n1, zero)
            gpu.upload(n2, zero)
            cl.bind(gpu.coarse, dtab, mtab, phasebuf, cl.U(len(ds)), cl.U(rows),
                    cl.U(words), cl.U(start >> 5), lengthbuf, cl.U(coarse_cap), n1, ids)
            gpu.launch(gpu.coarse, words, rows)
            gpu.read(n1, counter)
            time_coarse += time.perf_counter() - tick
            k = int(counter[0])
            if k > coarse_cap:
                raise RuntimeError("coarse capacity exceeded; reduce --batch-log")
            coarse_total += k
            if not k:
                continue
            tick = time.perf_counter()
            cl.bind(gpu.fine, ftab, rawbuf, cl.U(len(fs)), cl.U(WANTED),
                    cl.U(start >> 5), ids, cl.U(k), cl.U(fine_cap), n2, hits)
            gpu.launch(gpu.fine, k)
            gpu.read(n2, counter)
            h = int(counter[0])
            if h > fine_cap:
                raise RuntimeError("fine capacity exceeded; reduce --batch-log")
            if h:
                result = np.empty((h, 2), dtype=np.uint32)
                gpu.read(hits, result)
                answer.extend(low + 1 + int(off[r]) + step * (start + int(x)) for r, x in result)
            time_fine += time.perf_counter() - tick
    finished = time.perf_counter()
    for buf in [dtab, ftab, mtab, phasebuf, rawbuf, lengthbuf, ids, hits, n1, n2] + extra_buffers:
        cl.safe(release_buffer(buf))
    answer.sort()
    if len(answer) != len(set(answer)) or not all(low < n <= low + width for n in answer):
        raise RuntimeError("invalid result range or multiplicity")
    seconds = finished - started
    report = dict(device=gpu.name, device_tables=device_tables, low=low, width=width,
                  wheel=wheel, roots=len(roots),
                  lanes=len(offsets), tile=tile, horizontal=horizontal, coarse=coarse_total,
                  rough=len(answer), setup=round(kernel0-started,3),
                  lane_tables=round(time_tables,3), coarse_seconds=round(time_coarse,3),
                  fine_seconds=round(time_fine,3),
                  kernels_transfers=round(finished-kernel0,3), seconds=round(seconds,3))
    return answer, report


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("low", type=int)
    ap.add_argument("width", type=int)
    ap.add_argument("--wheel", default="23,29")
    ap.add_argument("--roots", help="comma-separated subset of the 41 base residues")
    ap.add_argument("--tile", default=128, type=int)
    ap.add_argument("--batch-log", default=28, type=int)
    ap.add_argument("--device-tables", action="store_true")
    ap.add_argument("--out", type=Path)
    ap.add_argument("--reference", type=Path)
    opt = ap.parse_args()
    roots = sorted(ROOTS if opt.roots is None else map(int, opt.roots.split(",")))
    if not roots or len(roots) != len(set(roots)) or not set(roots) <= ROOTS:
        ap.error("invalid roots")
    answer, report = search(opt.low, opt.width, roots, tuple(map(int, opt.wheel.split(","))),
                            opt.tile, opt.batch_log, opt.device_tables)
    data = "".join(f"{n}\n" for n in answer).encode("ascii")
    report["sha256_lf"] = hashlib.sha256(data).hexdigest()
    if opt.reference:
        allowed = {2520*r for r in roots}
        with opt.reference.open() as src:
            expected = [n for line in src if opt.low < (n := int(line)) <= opt.low + opt.width
                        and n % M in allowed]
        if answer != expected:
            raise RuntimeError(f"reference mismatch: missing {sorted(set(expected)-set(answer))[:8]}, "
                               f"extra {sorted(set(answer)-set(expected))[:8]}")
        report["reference_count"] = len(expected)
    if opt.out:
        opt.out.write_bytes(data)
    print(json.dumps(report))


if __name__ == "__main__":
    main()
