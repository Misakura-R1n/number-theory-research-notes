from pathlib import Path
from math import prod, lcm, gcd
import numpy as np
from sympy import primerange, isprime, factorint, divisor_count
from collections import Counter
J=[1,2,3,4,5,6,8,9,10,12,18,20,24]
P=list(map(int,primerange(3,5000)))
B0=151200
N=10**22
out=[]
def countfactor(n): return prod(e+1 for e in factorint(n).values())
def run(B,length):
 base=N//B+1
 masks=np.ones(length,dtype=bool)
 for j in J[:4]:
  c=B//j
  for p in P:
   if c%p:
    residue=(pow(c,-1,p)-base)%p
    masks[residue::p]=False
 rows=[]
 for h in np.flatnonzero(masks):
  n=B*(base+int(h))
  if all(isprime(n//j-1) for j in J[:4]): rows.append(n)
 counts={4:len(rows)}
 for j in J[4:]:
  rows=[n for n in rows if isprime(n//j-1)]
  counts[j]=len(rows)
  if j==6: first6=rows.copy()
 if not first6:
  print(B,length,counts,'no six',flush=True);return
 best=(0,0,0)
 for n in first6:
  for k in range(7,257):
   f=factorint(n-k);tau=prod(e+1 for e in f.values())
   if tau>k+2:
    if (k-1)>best[0]:best=(k-1,n,f)
    break
  else: print('unresolved above 256',n)
 print(B,length,counts,'best exact prefix',best,flush=True)
for p,L in [(7,5000000),(19,5000000),(31,5000000),(37,5000000),(41,1000000)]:
 B=lcm(B0,prod(primerange(p+1)))
 run(B,L)
