"""Exact minimum size and forced donor property for a cover of the 2-mod-4 fibre."""
from transfer_bound import *
from transfer_deep import calc
from sympy import isprime,factorint

def main():
    donors=dict((m,q) for q,m in pool_of(ROOT/'witness-half-no2.txt'))
    baseline=json.loads((HERE/'transfers-through-ten.json').read_text())
    certified=[F(0)];report=[]
    for row in baseline:
        k=row['transfers'];goal=F(row['maximum_old_mass']);proof=row['witness']
        assert calc(proof)[2]==goal
        delta=goal-certified[-1]
        cap=delta.denominator//delta.numerator
        pool=sorted((d//gcd(d,2),d) for d in range(3,2*cap+1) if d//gcd(d,2)<=cap and isprime(2*d+1))
        opt,w,n=search(pool,k,goal,certified[-1],cert=proof,prior=certified) if goal<1 else (goal,proof,0)
        assert calc(w)[2]==opt;certified.append(opt)
        report.append(dict(k=k,upper=str(opt),witness=w,cutoff=cap,states=n))
        print(k,opt,cap,n,flush=True)
    n=9;bound=144
    pool=sorted((d//gcd(d,2),d) for d in range(3,2*bound+1) if d//gcd(d,2)<=bound and isprime(2*d+1))
    dead=[]
    # A prime p at exponent e in a used denominator requires at least p labels
    # divisible by p**e in an irredundant cover. Apply also to the finite pool
    # itself; no label ruled out at one step is available at the next.
    while True:
        bad=[]
        for q,d in pool:
            for p,e in factorint(q).items():
                if p>n or sum(h%(p**e)==0 for h,a in pool)<p:
                    bad.append((q,d,p,e));break
        if not bad:break
        dead.append(bad);to_drop={d for q,d,p,e in bad}
        pool=[(q,d) for q,d in pool if d not in to_drop]
    assert all(d in donors for q,d in pool)
    report=dict(maxima=report,denominator_cap_for_nine=bound,elimination_rounds=dead,
                surviving_donors=pool,fresh_labels_in_any_nine_cover=0)
    (HERE/'unrestricted-nine.json').write_text(json.dumps(report,indent=2),encoding='ascii')
    print('surviving',len(pool),'all original donors',flush=True)
if __name__=='__main__':main()
