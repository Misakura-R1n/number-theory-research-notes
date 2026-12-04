"""Audit partial prime-power certificates for the actual 2R threshold."""
from fractions import Fraction as Q
import json
from check import HERE, proven_prime
from support_decision import decide_support

def alignment(s, d):
    from math import prod
    r = prod(s); x=2*r; a=min(s)
    assert d==r-2*prod(p-1 for p in s)>0
    gain=[]
    ww=[]
    for p in s:
        power=p
        while power<x:power*=p
        w=Q(x,power)
        assert Q(1,p)<w<=1
        ww.append(w);gain.append((w-Q(1,p),p))
    gain.sort(reverse=True)
    base=Q(2*(a-1),2*a-1)*Q(56,81)+1-Q(1,a)
    required=Q(2*d*r,r-d)
    partial=base; trigger=None
    for i,(g,p) in enumerate(gain,1):
        partial+=g
        if partial>=required:
            trigger=i;break
    special_two_d=sum(w>=1-Q(1,4*d) for w in ww)>=2*d
    simple_third=(d==3 and sum(w>=Q(9,10) for w in ww)>=6)
    simple_unit=(d==1 and any(w>=Q(4,5) for w in ww))
    exact=decide_support(sorted(s),construct=False,primality_test=proven_prime)
    assert not (special_two_d or simple_third or simple_unit or trigger is not None) or exact['possible']
    return dict(d=d,r=r,rank=len(s),minimum_selected=trigger,top_gain_fraction=[str(z) for z,p in gain],
                weights=[str(v) for v in ww],two_d_close=special_two_d,six_close_d3=simple_third,
                one_close_d1=simple_unit,full_support_possible=exact['possible'])
def run():
    src=json.loads((HERE/'source-audit.json').read_text());cmp=json.loads((HERE/'companion-audit.json').read_text())
    ss={t['radical']:t for z in src['oeis'].values() for t in z['selected']}
    ss.update({t['radical']:t for t in cmp['squarefree_matches']})
    ss.update({x['result']['radical']:x['result'] for x in cmp['completions']})
    rows=[alignment(t['support'],t['delta']) for r,t in sorted(ss.items())]
    assert Q(448,729)+Q(4,5)+Q(3,5)>Q(2*385,384)
    assert Q(91,15)>=Q(6*273,273-3)
    (HERE/'alignment.json').write_text(json.dumps(rows,indent=2)+'\n')
    print('radicals',len(rows),'passing partial certificate',sum(t['minimum_selected'] is not None for t in rows))
if __name__=='__main__':run()
