from pathlib import Path
from sympy import primerange
from math import gcd
import json
z=json.loads(Path('geo-719-24.json').read_text())
R=255*397*719;F=256*396*718
with Path('397-independent-rows.txt').open('w') as f:
    for a,b,spans in z['sections']:
        if not spans:continue
        for p in primerange((F+a+2)//3,(F+b)//3+1):
            M=R*p;B=F*(p-1);h=gcd(M,B)
            if 3%h==0:print(397,719,p,B//h,M//h,1,file=f)
