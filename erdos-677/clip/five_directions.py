"""Exact, unbounded-scale check along every primitive centre direction up to a stated height."""

from fractions import Fraction
from math import gcd, isqrt, lcm
from itertools import combinations
from argparse import ArgumentParser


def fifth_root(n):
    x=1<<((n.bit_length()+4)//5)
    while True:
        y=(4*x+n//x**4)//5
        if y>=x:break
        x=y
    assert x**5<=n<(x+1)**5
    return x


def rational_directions(a,b,limit):
    den=100*limit**2
    num=fifth_root(b*den**5//a)
    assert a*num**5 <= b*den**5 < a*(num+1)**5
    assert den//gcd(num,den)>limit
    # A true direction satisfies |v/u-num/den|<3/u^2. With consecutive
    # convergents around u, primitive coordinates in one adjacent basis are
    # bounded by 11 (see the proof in slope-obstruction.md).
    R,S=num,den;J=(0,1,-num);I=(1,0,den)
    combos=[(r,s) for r in range(-11,12) for s in range(-11,12) if gcd(r,s)==1]
    found=set()
    while S:
        t,rem=divmod(R,S);R,S=S,rem
        V,U,H=t*I[0]+J[0],t*I[1]+J[1],t*I[2]+J[2]
        for r,s in combos:
            u=r*U+s*I[1]
            if not 0<u<=limit:continue
            if abs(r*H+s*I[2])*u>3*den:continue
            v=r*V+s*I[0]
            if v>u:found.add((u,v))
        J,I=I,(V,U,H)
        if U>limit:break
    return found


def coeffs(a,b,u,v,mod=None):
    if mod is None:return a*v**5-b*u**5,-5*(a*v**3-b*u**3),4*(a*v-b*u)
    return ((a*pow(v,5,mod)-b*pow(u,5,mod))%mod,
            (-5*(a*pow(v,3,mod)-b*pow(u,3,mod)))%mod,4*(a*v-b*u)%mod)


def build_sieve(a,b):
    primes=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
    tests=[]
    for p in primes:
        good=[]
        for ratio in range(p+1):
            x,y=(0,1) if ratio==p else (1,ratio)
            A,B,C=coeffs(a,b,x,y,p)
            good.append(any((A*z**4+B*z*z+C)%p==0 for z in range(p)))
        lookup=[[good[p if u==0 else (v*pow(u,-1,p))%p] for v in range(p)] for u in range(p)]
        tests.append((p,lookup))
    return tests


def run(digits):
    limit=10**digits;tot=after=0;allsolutions=[]
    for a,b in combinations([1,2,3,4,6,12],2):
        if 12%(a*b) or gcd(a,b)>1:continue
        directions=rational_directions(a,b,limit)
        # For x<32, there was no need to use the approximation lemma. Its
        # finitely many possibilities can be added directly, since y<2x.
        for x in range(3,32):
            for y in range(x+1,2*x):
                h=gcd(x,y);directions.add((x//h,y//h))
        tests=build_sieve(a,b);left=0;sol=[]
        for u,v in directions:
            if any(not table[u%p][v%p] for p,table in tests):continue
            left+=1;A,B,C=coeffs(a,b,u,v);assert A!=0
            disc=B*B-4*A*C
            if disc<0:continue
            d=isqrt(disc)
            if d*d!=disc:continue
            for sign in set((d,-d)):
                h2,r=divmod(-B+sign,2*A)
                if r or h2<=0:continue
                h=isqrt(h2)
                if h*h!=h2:continue
                n=h*u-3;m=h*v-3
                if n<0:continue
                equal=lcm(*range(n+1,n+6))==lcm(*range(m+1,m+6))
                assert not(equal and m>=n+5),(n,m)
                sol.append((n,m,equal))
        tot+=len(directions);after+=left;allsolutions.extend(sol)
        print('ratio',a,b,'directions',len(directions),'after congruences',left,'product solutions',sorted(sol),flush=True)
    print('VERIFIED primitive earlier-centre denominator <= 10^'+str(digits),'directions',tot,'after congruences',after,'all scales',len(allsolutions),'product solutions; zero disjoint LCM collisions')


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('digits',type=int,nargs='?',default=1000);q=p.parse_args();run(q.digits)
