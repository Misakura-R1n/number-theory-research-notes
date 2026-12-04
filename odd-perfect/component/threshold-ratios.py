import ast,re,math,json
from fractions import Fraction
from pathlib import Path
from support_decision import _complete_above_floors
out=[]
for line in (Path('k8-17')/'threshold-upper.log').read_text(encoding='utf-8-sig').splitlines():
    if not line.startswith('SUPPORT'):continue
    S=ast.literal_eval(line[line.index('['):line.index(']')+1])
    R=math.prod(S)
    def test(X,witness=False):
        a=[]
        for p in S:
            e=1
            while p**(e+1)<X:e+=1
            a.append(e)
        return _complete_above_floors(S,a,X,{'possible':False},construct=witness)
    lo=max(S);hi=2*R+1
    if not test(lo)['possible']:continue
    assert not test(hi)['possible']
    while hi-lo>1:
        n=(lo+hi)//2
        if test(n)['possible']:lo=n
        else:hi=n
    W=test(lo,True);assert W['possible'] and min(p**(e+1) for p,e in zip(S,W['witness']['exponents']))==lo
    out.append(dict(S=S,R=R,X=lo,ratio=str(Fraction(lo,R)),witness=W['witness']))
    print(S,round(lo/R,7),W['witness']['exponents'])
Path('k8-17/optimal-small-examples.json').write_text(json.dumps(out,indent=2))
