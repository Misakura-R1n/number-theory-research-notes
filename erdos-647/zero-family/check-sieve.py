import math, subprocess,tempfile
from pathlib import Path
import sympy as s
d=Path(__file__).resolve().parent
for B,last,limit in [(151200,24,61),(144403552893600,9,61),(5342931457063200,12,61),(5342931457063200,16,661)]:
 first=12345; count=16341
 J=[j for j in (1,2,3,4,5,6,8,9,10,12,16,18,20,24) if j<=last];P=list(s.primerange(2,limit+1))
 direct=[t for t in range(first,first+count) if not any((B*t//j-1)%p==0 for j in J for p in P)]
 with tempfile.TemporaryDirectory() as tmp:
  out=Path(tmp)/'out.txt'
  subprocess.run([str(d/'zero-sieve.exe'),str(B),str(first),str(count),str(last),str(limit),str(out)],check=True)
  found=list(map(int,out.read_text().split()))
 assert found==direct
 print('direct residue check passed',B,len(found))
