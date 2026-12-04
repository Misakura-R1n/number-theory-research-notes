from pathlib import Path
from math import gcd,prod
import json
here=Path(__file__).resolve().parent
data=json.loads((here/'source-tails/k15-frontier.json').read_text())
prefix=sorted({tuple(s[:j]) for s,*_ in data for j in range(8,len(s)+1)})
with (here/'source-tails/mixed-three-prefix-detect.txt').open('w') as f:
    for s in prefix:
        # Squarefree radical uniquely identifies its prime support.
        a=prod(s);print(a>>64,a%(2**64),s[-1],file=f)
