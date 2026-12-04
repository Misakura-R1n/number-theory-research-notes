"""Run a separately implemented restricted row search. Compare labelled graphs exactly."""
import ctypes
import json
import random
import sys
from functools import cache
from pathlib import Path

import bounded_common as base


@cache
def native():
    fn = ctypes.CDLL(str(base.HERE/'restricted_links.dll')).restricted_links
    ptr = ctypes.POINTER(ctypes.c_uint)
    fn.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int),
                   ptr, ptr, base.ladder.callback_type]
    fn.restype = None
    return fn


def restricted(n, d, mins, ts, callback):
    s = {12: 8, 15: 10}[n]
    blocked = (ctypes.c_uint*n)(*(sum(1<<j for j in range(n) if ts[n*i+j].bit_count()==s)
                                   for i in range(n)))
    native()(n, s, d, mins, ts, blocked, callback)


original = base.row_engine
def control(n, d, mins, ts, callback):
    s = {12: 8, 15: 10}[n]
    expected = set()
    actual = set()
    @base.ladder.callback_type
    def old(row):
        R = tuple(row[:n])
        if all(v.bit_count() <= s for v in R) and all(
                not R[i] & (1<<j) or ts[n*i+j].bit_count() < s for i in range(n) for j in range(i)):
            expected.add(R)
    @base.ladder.callback_type
    def new(row):
        R = tuple(row[:n])
        assert R not in actual
        actual.add(R)
        callback(row)
    original()(n,d,mins,ts,old)
    restricted(n,d,mins,ts,new)
    assert actual==expected


if 'check' in sys.argv:
    base.row_engine = lambda: control
else:
    base.row_engine = lambda: restricted

if __name__ == '__main__':
    import time
    if sys.argv[1]=='check':
        start = time.monotonic()
        for n, count, file, threshold in [(12,40,base.HERE.parent/'erdos500-14/level-12.txt',134),
                                          (15,80,base.SOURCE/'level-15.txt',273)]:
            parents = [p for line in file.read_bytes().split() if (p:=int(line,16)).bit_count()==threshold]
            selection = random.Random(526391).sample(parents,count)
            links = sum(base.analyze((n,p))[0] for p in selection)
            assert links>0
            print(n,count,links,'exact row sets match',round(time.monotonic()-start,2),flush=True)
    else:
        base.main(*map(int, sys.argv[1:]))
