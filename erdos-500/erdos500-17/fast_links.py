"""Enumerate links using the independent row algorithm, quotienting twin relabelings."""
from ctypes import CDLL, POINTER, c_int, c_uint
from functools import cache
from itertools import combinations
from pathlib import Path
import subprocess

from larger import HERE, PREVIOUS, ladder


def compile_legacy():
    code=(PREVIOUS/'link_recheck.cpp').read_text(encoding='utf8').replace('[14]','[17]')
    path=HERE/'legacy17.cpp'
    path.write_text(code,encoding='utf8')
    subprocess.run(['g++','-O3','-mpopcnt','-fno-tree-vectorize','-std=c++20',
                    '-static-libgcc','-static-libstdc++','-shared',str(path),
                    '-o',str(HERE/'legacy17.dll')],check=True)


@cache
def engine():
    fn=CDLL(str(HERE/'legacy17.dll')).rowlinks
    fn.argtypes=[c_int,c_int,POINTER(c_int),POINTER(c_uint),ladder.callback_type]
    fn.restype=None
    return fn


def transpositions(n,edges):
    # Two points are interchangeable precisely when all triples using one of
    # them and two other points agree with the corresponding swapped triples.
    present=set(edges)
    available=set(range(n))
    generators=[]
    for i in range(n):
        if i not in available:
            continue
        for j in sorted(available-{i}):
            if all(((tuple(sorted((i,a,b))) in present)==(tuple(sorted((j,a,b))) in present))
                   for a,b in combinations(set(range(n))-{i,j},2)):
                available.remove(j)
                generators.append((i,j))
        available.remove(i)
    return generators


def swap(rows,i,j):
    flip=(1<<i)|(1<<j)
    out=[r^flip if ((r>>i)^(r>>j))&1 else r for r in rows]
    out[i],out[j]=out[j],out[i]
    return tuple(out)


def prepare(n,edges,degrees):
    table=(c_uint*(n*n))()
    for a,b,c in edges:
        for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):
            table[i*n+j]|=1<<k
            table[j*n+i]|=1<<k
    return table,transpositions(n,edges)


def generate(order,edges,degrees,degree,prepared):
    old=order-1
    table,gens=prepared
    mins=(c_int*old)(*(degree-d for d in degrees))
    rows=[]
    @ladder.callback_type
    def receive(ptr):
        rows.append(tuple(ptr[:old]))
    engine()(old,degree,mins,table,receive)
    unseen=set(rows)
    assert len(rows)==len(unseen)
    pairs=ladder.comb(old,2)
    result=set()
    while unseen:
        first=unseen.pop()
        link=[(i,j,old) for i,j in pairs if first[i]>>j&1]
        assert len(link)==degree
        result.add(ladder.canonical(order,edges+link))
        queue=[first]
        while queue:
            current=queue.pop()
            for a,b in gens:
                sibling=swap(current,a,b)
                if sibling in unseen:
                    unseen.remove(sibling)
                    queue.append(sibling)
    return result,len(rows)


if __name__=='__main__':
    compile_legacy()
