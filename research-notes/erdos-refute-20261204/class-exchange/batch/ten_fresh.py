"""Test a ten-label irredundant filling that uses any fresh label."""
from transfer_bound import *
from sympy import factorint,isprime
from time import monotonic
def run():
    n=10;pool=[]
    for m in range(3,2**n+1):
        q=m//gcd(2,m)
        if isprime(2*m+1) and sum(e*(p-1) for p,e in factorint(q).items())<n:pool.append((q,m))
    donor={m for q,m in pool_of(ROOT/'witness-half-no2.txt')}
    new=sorted((q,m) for q,m in pool if m not in donor)
    assert new==[(64,128),(192,384)]
    assert [(q,m) for q,m in pool if q%64==0]==new
    # A private point modulo 192 forces r_64 = r_192+32 mod 64.
    # All lower-v2 classes are invariant under L/2, which flips that digit.
    # The only entire two-point orbits covered by the high pair are a single class modulo 96.
    virtual=96;min_old=1-F(1,virtual)
    old=[F(0)]+[F(r['upper']) for r in json.loads((HERE/'unrestricted-nine.json').read_text())['maxima']]
    real=sorted((q,m) for q,m in pool if m in donor and q<=1/(min_old-old[7]))
    nodes=0;tests=0;w=None
    def visit(start,used,terms,L,mass):
        nonlocal nodes,tests,w
        nodes+=1;t=8-len(used)
        if not t:
            if mass<min_old:return False
            tests+=1
            for r in range(gcd(L,virtual)):
                add,gain=additions(terms,virtual,r)
                if gain+mass==1:
                    w=dict(old=used,virtual=r);return True
            return False
        for i in range(start,len(real)-t+1):
            q,m=real[i]
            if mass+sum(F(1,h) for h,d in real[i:i+t])<min_old:break
            if any(old[8-h]+F(h,q)<min_old for h in range(1,t+1)):break
            for r in range(gcd(q,L)):
                if any(v==q and a==r for b,v,a in used):continue
                add,gain=additions(terms,q,r)
                if gain>0 and visit(i+1,used+[(m,q,r)],terms+add,lcm(L,q),mass+gain):return True
        return False
    st=monotonic();possible=visit(0,[],[],1,F(0))
    rec=dict(surviving=pool,fresh=new,virtual=virtual,nodes=nodes,terminal_tests=tests,possible=possible,witness=w)
    (HERE/'ten-label-fresh.json').write_text(json.dumps(rec,indent=2),encoding='ascii')
    print(nodes,tests,possible,w,round(monotonic()-st,1),flush=True)
if __name__=='__main__':run()
