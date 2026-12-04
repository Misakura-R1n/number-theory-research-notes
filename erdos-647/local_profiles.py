from functools import cache
from math import gcd, prod
from collections import Counter

@cache
def v(x,p):
    c=0
    while x%p==0:
        c+=1
        x//=p
    return c


def counts(bound):
    tau=[0]*(bound+1)
    for d in range(1,bound+1):
        for i in range(d,bound+1,d):
            tau[i]+=1
    return tau


def check(coords,tau):
    for j in range(1,len(tau)):
        t=tau[j]
        for p,h in coords:
            if h:
                t=t//(v(j,p)+1)*(v(j+h,p)+1)
        if 2*t>j+2:
            return j
    return 0


def find():
    base=360360
    M=base*323
    tau=counts(1500)
    def tau_local(g):
        return prod(v(g,p)+1 for p in (2,3,5,7,11,13,17,19))
    tab={d:tau_local(d) for d in {gcd(j,M) for j in range(1,1800)}}
    root=[]
    for t in range(323):
        a=base*t
        for j in range(1,1537):
            g=gcd(a-j,M)
            if g not in tab: tab[g]=tau_local(g)
            if 2*tab[g]>j+2:break
        else:root.append(a)
    found={}
    for a in root:
        for h3 in [0,9,18,27,36,45,54,63]:
            for h2 in range(0,129,8):
                coords=[(2,h2),(3,h3),(17,(-a)%17),(19,(-a)%19)]
                if not check(coords,tau):
                    found[a//2520]=coords
                    break
            if a//2520 in found: break
    print("open roots",len(root),"admissible profiles",len(found))
    print("missing",[a//2520 for a in root if a//2520 not in found])
    return found


if __name__=="__main__":
    print(find())
