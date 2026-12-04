import json
from pathlib import Path
from hashlib import sha256
import numpy as np
from sympy import primerange
from local_profiles import find

HERE = Path(__file__).resolve().parent


def all_tau(limit):
    tau = np.ones(limit + 1, dtype=np.uint16)
    tau[0] = 0
    for p in primerange(2, limit + 1):
        tau[p::p] *= 2
        power = p * p
        e = 2
        while power <= limit:
            arr = tau[power::power]
            arr[:] = arr // e * (e+1)
            e += 1
            power *= p
    return tau


def valuations(p, limit):
    result = np.zeros(limit + 1, dtype=np.uint8)
    power = p
    while power <= limit:
        result[power::power] += 1
        power *= p
    return result


def main():
    profiles = find()
    end = 2**21
    primes = (2,17,19)
    tables = {p:valuations(p,end + 18) for p in primes}
    baseline = all_tau(end)[1:]
    original = baseline.copy()
    # Remove all three original valuations once for every exact replacement.
    for p in primes:
        baseline //= 1+tables[p][1:end+1]
    js = np.arange(1,end+1,dtype=np.int32)
    stats = []
    for root, coords in profiles.items():
        hs = dict(coords)
        local = baseline.copy()
        # For the chosen range tau(j) <= 336 and all multipliers have product
        # at most 22*6*6, so do the generic products in 32-bit arithmetic.
        local = local.astype(np.int32)
        for p in primes:
            h = hs[p]
            local *= 1+tables[p][1+h:end+1+h]
        margin = js+2-2*local
        failed = js[margin<0]
        if failed.size:
            raise ArithmeticError((root, failed[0]))
        stats.append(dict(root=root, h2=hs[2], h17=hs[17], h19=hs[19],
                          equality_shifts=js[margin==0].tolist(),
                          min_margin_after_100=int(margin[100:].min())))
    manifest = dict(through=end, global_max_tau=int(original.max()), cases=stats,
                    tau_checksum=sha256(original.tobytes()).hexdigest())
    (HERE/"profile-prefix-check.json").write_text(json.dumps(manifest,indent=2),encoding="utf8")
    print(len(stats),"profiles verified; through",end,"max ordinary tau",original.max())


if __name__=="__main__":
    main()
