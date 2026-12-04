from pathlib import Path
from math import prod
from fractions import Fraction
import json,ast,hashlib
root=Path(__file__).resolve().parent
def run():
    data=[]
    for l in (root/'supports.log').read_text().splitlines():
        if not l.startswith('S '):continue
        p=tuple(ast.literal_eval(l[2:l.rindex(']')+1]))
        R=prod(p);delta=R-2*prod(v-1 for v in p)
        assert delta==int(l.split()[-1])
        ex=[]
        for q in p:
            a=1
            while q**(a+1)<R:a+=1
            assert q**(a+1)>=R and (a==1 or q**a<R)
            ex.append(a)
        ns=[q**a for q,a in zip(p,ex)]
        ss=[(q*v-1)//(q-1) for q,v in zip(p,ns)]
        n=prod(ns);sigma=prod(ss)
        gaps=[2*(n//q)-(sigma//s)*((v-1)//(q-1)) for q,v,s in zip(p,ns,ss)]
        components=[q*v for q,v in zip(p,ns)];X=min(components)
        assert sigma>=2*n
        data.append(dict(support=p,D=delta,R=R,exponents=ex,n=n,sigma=sigma,abundance_excess=sigma-2*n,deletion_gaps=gaps,components=components,
                         minimum=X,ratio=str(Fraction(X,R)),primitive=all(g>0 for g in gaps),nondeficient_deleted=[q for q,g in zip(p,gaps) if g<=0]))
    good=sorted((a for a in data if a['primitive']),key=lambda r:Fraction(r['ratio']))
    assert len(good)==2 and [a['ratio'] for a in good]==['2187/1729','13727168569/9746823945']
    (root/'baseline-certificates.json').write_text(json.dumps(data,indent=2)+'\n')
    print('support, D, minimum baseline exponents, one nondeficient deletion or primitive')
    for a in data:print(a['support'],a['D'],a['exponents'],('primitive' if a['primitive'] else a['nondeficient_deleted'][0]))
if __name__=='__main__':run()
