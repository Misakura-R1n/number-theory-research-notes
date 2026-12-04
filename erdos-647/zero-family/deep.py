import math, time
import numpy as np
from sympy import primerange, isprime, factorint, divisor_count
from collections import Counter
J=[1,2,3,4,5,6,8,9,10,12,18,20,24]
P=list(map(int,primerange(3,600)))
def run(pmax,tstart,howmany):
 B=math.lcm(151200,math.prod(primerange(pmax+1)))
 first=10**22//B+1+tstart;chunk=2000000
 assert B*(first+howmany)<3317044064679887385961981
 cnt=Counter();best=0; top=[]
 hits=[(p,(pow(B//j,-1,p)-first)%p) for p in P if (B%p) for j in J[:8]]
 for d in range(0,howmany,chunk):
  length=min(chunk,howmany-d);mask=np.ones(length,dtype=bool)
  for p,r in hits:mask[(r-d)%p::p]=False
  for ii in np.flatnonzero(mask):
   n=B*(first+d+int(ii))
   if not all(isprime(n//j-1) for j in J[:8]):continue
   cnt['P1-6,8,9']+=1
   for k in range(7,120):
    if k in J[:8]:continue
    f=factorint(n-k);t=math.prod(e+1 for e in f.values())
    if t>k+2:
     cnt['true pass '+str(k-1)]+=1
     if k-1>=best:
      if k-1>best:top=[];best=k-1
      if len(top)<5:top.append((n,k,t,f))
     break
   else:print('unresolved 120',n,flush=True)
 print('pmax',pmax,'range',first,howmany,'first-last n',B*first,B*(first+howmany-1),'counts',cnt,'best',top,flush=True)
run(37,5000000,180000000)
run(31,5000000,180000000)
run(41,1000000,12000000)
