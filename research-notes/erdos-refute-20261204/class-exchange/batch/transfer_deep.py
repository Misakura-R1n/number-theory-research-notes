from transfer_bound import *
def calc(w):
    terms=[];L=1;mass=F(0)
    for m,q,r in w:
        more,gain=additions(terms,q,r)
        terms+=more;mass+=gain;L=lcm(L,q)
    return terms,L,mass
def extend(w,pool):
    terms,L,old=calc(w);positive=F(0);addition=None;used={x[0] for x in w}
    for q,m in pool:
        if F(1,q)<positive:break
        if m in used:continue
        for r in range(gcd(L,q)):
            _,gain=additions(terms,q,r)
            if gain>positive:addition=(m,q,r);positive=gain
    assert addition is not None
    return old+positive,w+[addition]
def main():
    old=json.loads((HERE/'transfer-lower-bounds.json').read_text())
    known=[F(0)]+[F(r['maximum_old_mass']) for r in old]
    w=old[-1]['witness']
    pool=pool_of(ROOT/'witness-half-no2.txt');groups=json.loads((ROOT/'one-repeat-repair-bound.json').read_text())
    for k in range(7,11):
        guess,cert=extend(w,pool)
        if k==10:
            # Odd fibre of the eleven-class Selfridge half-cover.
            s=Path(HERE/'selfridge-half.txt').read_text().splitlines()
            special=[]
            for row in s:
                m,a=map(int,row.split())
                if m==2:continue
                g=gcd(m,2);assert (a-1)%g==0
                q=m//g
                r=((a-1)//g)*pow(2//g,-1,q)%q
                special.append((m,q,r))
            if calc(special)[2]==1:guess,cert=F(1),special
        assert calc(cert)[2]==guess and {m for m,q,r in cert}<={m for q,m in pool}
        oldmax=known[-1];delta=guess-oldmax
        cutoff=delta.denominator//delta.numerator
        print('start',k,guess,cutoff,flush=True)
        if guess<1:best,w,nodes=search([v for v in pool if v[0]<=cutoff],k,guess,oldmax,cert=cert,prior=known)
        else:best,w,nodes=guess,cert,0
        assert calc(w)[2]==best
        fresh=0 if best==1 else lower_fresh(best,groups['groups'],groups['limit'])[0]
        row=dict(transfers=k,maximum_old_mass=str(best),last_q_cutoff=cutoff,states=nodes,witness=w,fresh_needed=fresh)
        known.append(best);old.append(row)
        (HERE/'transfers-through-ten.json').write_text(json.dumps(old,indent=2),encoding='ascii')
        print(k,best,nodes,fresh,w,flush=True)
        if best==1:break
if __name__=='__main__':main()
