"""Check the two even covers and the infinite 23-smooth obstruction for the first."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod
from pathlib import Path


ROOT=Path(__file__).resolve().parent
def primes_to(n):
    good=bytearray(b'\1')*(n+1);good[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if good[p]:good[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [i for i,v in enumerate(good) if v]


H=10**8; primes=primes_to(isqrt(2*H+1)); coords=[p for p in primes if p<=23]
def prime(n):
    for p in primes:
        if p*p>n:break
        if n%p==0:return False
    return n>=2


def check_rows(name):
    rows=[tuple(map(int,s.split())) for s in (ROOT/name).read_text().splitlines()]
    assert all(len(p)==2 and p[0]>=2 and prime(2*p[0]+1) and 0<=p[1]<p[0] for p in rows)
    assert len(set(m for m,a in rows))==len(rows)
    L=lcm(*(m for m,a in rows));assert all(any(t%m==r for m,r in rows) for t in range(L))
    print(name,len(rows),L);return {m for m,a in rows}


D={23:[23,69,138,230,299,345,506,6348,7406,8993,158171],
   19:[95,114,209,228,285,323,380,5415,8303,13718,82308,96026,137180],
   17:[51,68,119,153,221,1734,3179,63869],
   13:[26,39,65,78,338,1014,1859,6591,17576,142805,171366],
   11:[11,33,44,363,726,1331,7986],7:[14,98,686],5:[5,125],
   3:[81,243,729,19683],2:[32768]}


def part(m,p):
    q=1
    while m%(q*p)==0:q*=p
    return q


def smooth_cap(banned):
    ds=[1];period=1
    for p in coords:
        powers=[1]
        while p*powers[-1]<=H:powers.append(p*powers[-1])
        period*=powers[-1]
        ds=[m*q for m in ds for q in powers if m*q<=H]
    assert len(ds)==len(set(ds))
    dead=set();gain={}
    for p,ls in D.items():
        assert len(ls)==len(set(ls)) and not (dead&set(ls)) and set(ls)<=set(ds)-banned
        assert all(m%p==0 and prime(2*m+1) for m in ls)
        cost=sum(F(1,part(m,p)) for m in ls);assert cost<1
        gain[p]=1/(1-cost);dead.update(ls)
    gross=prod(1+gain[p]/(p-1) for p in coords)
    fac=prod(t.denominator for t in gain.values());cut=0
    for m in ds:
        if m>1 and m not in banned and m not in dead and prime(2*m+1):continue
        w=fac
        for p,t in gain.items():
            if m%p==0:w=(w//t.denominator)*t.numerator
        cut+=(period//m)*w
    cap=gross-F(cut,period*fac)
    assert cap==F(528744446303012944919897267905633563737461873851135234382027,
                  529695211849928093670344009892312767581032094357094400000000)<1
    print('23-smooth cap for the 1152 complement:',cap,float(cap))


if __name__=='__main__':
    first=check_rows('even-closed-1152.txt');second=check_rows('even-closed-4320.txt')
    assert {m for m in second if m<=35}=={2,3,6,9,18}
    smooth_cap(first)
