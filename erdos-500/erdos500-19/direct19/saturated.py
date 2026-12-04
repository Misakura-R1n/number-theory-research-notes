from two_new_sat import *
def links(mask,budget=20000,n=10):
    pool=IDPool();q={p:pool.id(p) for p in P};xs=list(q.values())
    tris=[t for j,t in enumerate(T) if mask>>j&1]
    rows=[[-q[p] for p in combinations(t,2)] for t in tris]
    rows+=CardEnc.equals(xs,78,vpool=pool,encoding=EncType.totalizer).clauses
    for x in range(17):
        incident=[q[p] for p in P if x in p];d=sum(x in t for t in tris)
        rows+=CardEnc.atleast(incident,78-d,vpool=pool,encoding=EncType.seqcounter).clauses
    for p in P:
        ws=[]
        for x in range(17):
            if x in p or tuple(sorted((*p,x))) not in tris:continue
            u=q[tuple(sorted((x,p[0])))];v=q[tuple(sorted((x,p[1])))]
            w=pool.id(('w',p,x));rows.extend(([-w,u],[-w,v]));ws.append(w)
        rows.append([q[p]]+ws)
    with Cadical195(bootstrap_with=rows) as sol:
        t=perf_counter();size=0
        while size<n:
            sol.conf_budget(budget);out=sol.solve_limited()
            if not out:print('end',out,size,round(perf_counter()-t,2),sol.accum_stats());return
            M=set(sol.get_model());selected=[-v for v in xs if v in M]
            sol.add_clause(selected);size+=1
        print('models',size,round(perf_counter()-t,2),sol.accum_stats())
if __name__=='__main__':
    mask=int(Path('seeds17.txt').read_text().splitlines()[int(sys.argv[1])],16);links(mask,int(sys.argv[2]),int(sys.argv[3]))
