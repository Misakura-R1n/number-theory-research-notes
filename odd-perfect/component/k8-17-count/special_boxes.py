from pathlib import Path
from math import prod
from collections import Counter
import json,sys
S=(3,5,17,353,929);R0=prod(S);F0=R0+1;D=3;G=F0*R0
assert F0==2*prod(x-1 for x in S)
Q=10**7
def cover(n,scale):
    i=1
    while i<=n:
        j=max(i+1,i+i//scale);yield i,min(n,j-1);i=j
def up(x,y):return -(-x//y)
def weight(l,h,L,U):
    t=h;e=1
    while t<2*L:t*=h;e+=1
    return min(Q,up(2*U*Q,l**e))
def test(a,b,c,d):
    l,h=F0+a,F0+b
    m=max(l,F0+up(G+c,b));n=F0+(G+d)//a
    if n<m:return False
    o=max(m,1+up(R0*l*m-D,d));p=1+(R0*h*n-D)//c
    if p<o:return False
    L,U=R0*l*m*o,R0*h*n*p
    spans=[(x,x) for x in S]+[(l,h),(m,n),(o,p)]
    ws=[weight(lo,hi,L,U) for lo,hi in spans]
    return sum(ws)+min((hi-1)*w for (_,hi),w in zip(spans,ws))>6*Q
def main(scale):
    nbox=0;keep=0;bins=[]
    for a,b in cover(2*F0-1,scale):
        runs=[]
        for c,d in cover(F0*(F0+b-1)-1,scale):
            nbox+=1
            if not test(a,b,c,d):continue
            keep+=1
            if runs and runs[-1][1]+1==c:runs[-1][1]=d
            else:runs.append([c,d])
        bins.append((a,b,runs))
    fn=Path(f'special-box{scale}.txt')
    fn.write_text(''.join(f'{a} {b} {len(s)}'+''.join(f' {c} {d}' for c,d in s)+'\n' for a,b,s in bins))
    print('scale',scale,'boxes',nbox,'kept',keep,'groups',len(bins),'maxruns',max(len(s) for a,b,s in bins))
if __name__=='__main__':main(int(sys.argv[1]))
