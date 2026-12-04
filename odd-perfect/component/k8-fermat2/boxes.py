"""Recover the precise rectangles from the retained rigorous 1/16 bounds."""
from pathlib import Path
import sys,json
from collections import Counter
from sympy import nextprime
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'k8-independent'))
sys.argv.append('16')
from fermat_boxes import F0 as F, G, ranges, box

def get_boxes():
    boxes=[]
    for a,b in ranges(2*F-1):
        if b-a<200 and int(nextprime(F+a-1))>F+b:continue
        for c,d in ranges(F*(F+b-1)-1):
            if c==d and not c%2:continue
            if a==b and c+((-G-c)%a)>d:continue
            result=box(a,b,c,d,10**7)
            if result is not None and result[0]>6*10**7:
                boxes.append([a,b,c,d])
    return boxes

if __name__=='__main__':
    boxes=get_boxes()
    assert len(boxes)==3389
    (here/'initial-boxes.json').write_text(json.dumps(boxes))
    print('u-range distribution',dict(sorted(Counter(a.bit_length() for a,b,c,d in boxes).items())))
    print('v-range distribution',dict(sorted(Counter(c.bit_length() for a,b,c,d in boxes).items())))
    print('rows by min width',dict(sorted(Counter(min(b-a+1,d-c+1).bit_length() for a,b,c,d in boxes).items())))
    print('v bins',len(set((c,d) for a,b,c,d in boxes)),'u bins',len(set((a,b) for a,b,c,d in boxes)))
