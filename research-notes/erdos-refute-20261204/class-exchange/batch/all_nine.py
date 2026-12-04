"""Enumerate the optimal nine-label donor sets, modulo translation of residues."""
from transfer_bound import *
from time import monotonic
def main():
    j=json.loads((HERE/'unrestricted-nine.json').read_text())
    pool=[tuple(v) for v in j['surviving_donors']];prior=[F(0)]+[F(r['upper']) for r in j['maxima']]
    nodes=0;types={};start=monotonic()
    def visit(index,used,terms,L,mass):
        nonlocal nodes
        nodes+=1;t=9-len(used)
        if t==0:
            if mass==1:types.setdefault(tuple(m for m,q,r in used),used)
            return
        for i in range(index,len(pool)-t+1):
            q,m=pool[i]
            if mass+sum(F(1,j) for j,d in pool[i:i+t])<1:break
            if any(prior[9-h]+F(h,q)<1 for h in range(1,t+1)):break
            for r in range(gcd(q,L)):
                if any(v==q and a==r for b,v,a in used):continue
                add,gain=additions(terms,q,r)
                if gain>0:visit(i+1,used+[(m,q,r)],terms+add,lcm(L,q),mass+gain)
    visit(0,[],[],1,F(0))
    rec={'nodes':nodes,'supports':[v for k,v in sorted(types.items())]}
    (HERE/'all-nine-covers.json').write_text(json.dumps(rec,separators=(',',':')),encoding='ascii')
    print('sets',len(types),'nodes',nodes,'sec',round(monotonic()-start,1),flush=True)
    print(list(types)[:20])
if __name__=='__main__':main()
