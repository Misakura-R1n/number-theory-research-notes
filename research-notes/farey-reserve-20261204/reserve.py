from bisect import bisect_right
from fractions import Fraction
from math import isqrt
from decimal import Decimal, localcontext

TASK = "L-goldbach-cut-bbbaaa64935c388162443f2a"
SCALE = 10**45
LEFT = 2**32
RIGHT = 2**35

def primes_up_to(n):
    flag = bytearray(b'\x01') * (n+1)
    flag[:2] = b'\x00\x00'
    for p in range(2, isqrt(n)+1):
        if flag[p]:
            flag[p*p::p] = bytes((n-p*p)//p+1)
    return [i for i in range(3,n+1,2) if flag[i]]

primes = primes_up_to(isqrt(RIGHT))
lower, upper = [SCALE], [SCALE]
for p in primes:
    lower.append(lower[-1]*(p-2)//p)
    upper.append(-(-upper[-1]*(p-2)//p))

def factorization(n):
    result={}
    for p in [2]+primes:
        if p*p>n:
            break
        while n%p==0:
            result[p]=result.get(p,0)+1
            n//=p
    if n>1:
        result[n]=1
    return result

def local_terms(n):
    ind=bisect_right(primes,isqrt(n))
    correction=Fraction(1,2)
    for p in factorization(n):
        if p>2:
            correction*=Fraction(p-1,p-2 if p*p<=n else p)
    size=2*n//3 - (n+2)//3 + 1
    return Fraction(189*size,500)*correction, ind

def margin(n):
    coeff, i=local_terms(n)
    lo, hi=coeff*lower[i]/SCALE, coeff*upper[i]/SCALE
    if lo**3>=n*n:
        verdict='satisfies'
    elif hi**3<n*n:
        verdict='fails'
    else:
        raise ArithmeticError(n)
    with localcontext() as ctx:
        ctx.prec=35
        term=Decimal(n)**(Decimal(2)/3)
        right=Decimal(lo.numerator)/lo.denominator
        ratio=right/term
        print(n,verdict,'rhs/lhs',f'{ratio:.15f}','rhs',f'{right:.8f}','lhs',f'{term:.8f}', 'factor',factorization(n))
    return verdict

def check_cube(num, den, n):
    return num**3 >= n*n*den**3

def check_single(n, i, has_small_odd_factor):
    odd=n//(n&-n)
    size=2*n//3-(n+2)//3+1
    top=189*size
    den=1000*SCALE
    # An odd prime above sqrt(n) is the only correction below one.
    # Any other odd prime at or below sqrt(n) more than compensates for it.
    # The base product alone is enough when the odd part is composite.
    if odd>isqrt(n) and not has_small_odd_factor:
        top*=odd-1
        den*=odd
    if check_cube(top*lower[i],den,n):
        return True
    # Lower bound can be too weak when there is a small odd prime.
    return margin(n)=='satisfies'

def last_failure():
    terminal=RIGHT
    checked_segments=0
    checked_even=0
    for i in range(len(primes),0,-1):
        start=max(primes[i-1]**2,LEFT)
        if terminal<start:
            continue
        R=isqrt(start)
        den=3000*SCALE*R
        coef=189*lower[i]*(R-1)
        def safe(n):
            return check_cube(coef*(n-1),den,n)
        if not safe(start):
            low,high=start,terminal+1
            while high-low>1:
                mid=(high+low)//2
                if safe(mid):
                    high=mid
                else:
                    low=mid
            top=low//2*2
            # The odd primes <= sqrt(n) are exactly primes[:i] in this segment.
            has_small=bytearray(max(0,top-start+1))
            for p in primes[:i]:
                first=(-start)%p
                if first<len(has_small):
                    count=1+(len(has_small)-1-first)//p
                    has_small[first::p]=bytes([1])*count
            for n in range(top,start-1,-2):
                checked_even+=1
                if not check_single(n,i,has_small[n-start]):
                    return n,checked_segments,checked_even
        checked_segments+=1
        if start==LEFT:
            break
        terminal=start-1
    return None,checked_segments,checked_even

if __name__=='__main__':
    for e in (31,32,33,34,35):
        margin(2**e)
    last, intervals, singles=last_failure()
    print('last failure on',LEFT,RIGHT,last,'complete higher prime-square intervals',intervals,'individual tests',singles)
    if last is not None:
        margin(last)
