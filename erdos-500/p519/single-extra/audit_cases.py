from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path
import json,subprocess
from classify import HERE,BASE,TS,TSSET,edges,igraph,N

def graph(E):
    missing=sorted(TSSET-E)
    return (igraph.Graph(n=N+len(missing),edges=[(v,N+i) for i,t in enumerate(missing) for v in t]),
            [0]*N+[1]*len(missing))

def transform(E,p):return {tuple(sorted(p[v] for v in t)) for t in E}

def labeling(E):
    g,col=graph(E)
    return g.canonical_permutation(color=col)[:N]

def legacy_input(P):
    g,colors=graph(P)
    def perms(col):
        ps=[p[:N] for p in g.automorphism_group(color=col)]
        assert all(sorted(p)==list(range(N)) and transform(P,p)==P for p in ps)
        return ps
    gs=perms(colors);covered=set();roots=[]
    for v in range(N):
        if v in covered:continue
        orbit=[v];covered.add(v)
        for u in orbit:
            for perm in gs:
                if perm[u] not in covered:
                    orbit.append(perm[u]);covered.add(perm[u])
        col=colors.copy();col[v]=2
        fixes=perms(col)
        assert all(p[v]==v for p in fixes);roots.append((v,fixes))
    lines=["485 89"]+[" ".join(map(str,t)) for t in sorted(P)]+[str(len(roots))]
    for v,gens in roots:
        lines.append(f"{v} {len(gens)}")
        lines.extend(" ".join(map(str,p)) for p in gens)
    return "\n".join(lines)+"\n"

def work(arg):
    tag,cl,models=arg; out=HERE/"audit"
    P=edges(int(cl["parent"],16));target=labeling(P)
    records=[]
    for row in cl["witnesses"]:
        E=edges(int(models[row["source"]]["mask"],16))
        parent=E-{tuple(row["f"]),tuple(row["g"])}|{tuple(row["t"])}
        order=labeling(parent)
        p=[0]*N
        for i,j in zip(order,target):p[i]=j
        assert sorted(p)==list(range(N)) and transform(parent,p)==P
        records.append(dict(source=row["source"],t=row["t"],f=row["f"],g=row["g"],permutation=p))
    inp=out/(tag+".in");inp.write_text(legacy_input(P),encoding="ascii")
    res=subprocess.run([str(HERE/"legacy_check.exe"),str(inp)],capture_output=True,text=True,check=True)
    ans,nbs,nodes=res.stdout.split()
    assert ans=="UNSAT"
    (out/(tag+".log")).write_text(res.stdout,encoding="ascii")
    # Construct a positive control by retaining the old displayed 87-edge link.
    w=cl["witnesses"][0]; raw=(BASE/f"control-{w['source']}.log").read_text().splitlines()[1].split()
    A=list(map(int,raw[1:])); link={(i,j) for i,j in combinations(range(N),2) if A[i]>>j&1}
    assert len(link)==87
    if all(e in link for e in combinations(w["t"],2)):
        link.remove(tuple(w["t"][:2]))
    assert all(not all(e in link for e in combinations(t,2)) for t in P)
    child=P|{(*e,18) for e in link}
    assert all(any(t not in child for t in combinations(q,3)) for q in combinations(range(19),4))
    outside=sorted(set(combinations(range(N),2))-link)
    ban=outside[12:]
    controls=[f"485 {len(link)} 486 405"]+[" ".join(map(str,t)) for t in sorted(P)]
    controls.extend([str(len(ban))]+[f"{a} {b} 0" for a,b in ban])
    ctrl=out/(tag+".ctrl");ctrl.write_text("\n".join(controls)+"\n",encoding="ascii")
    checked=subprocess.run([str(HERE/"verify89.exe"),str(ctrl)],capture_output=True,text=True,check=True)
    last=checked.stdout.splitlines()[-2:]
    assert last[0].startswith("SAT ")
    actual=list(map(int,last[1].split()))
    trial={(a,b) for a,b in combinations(range(N),2) if actual[a]>>b&1}
    assert len(trial)==len(link) and all(not all(e in trial for e in combinations(t,2)) for t in P)
    (out/(tag+".positive.log")).write_text(checked.stdout,encoding="ascii")
    return dict(case=tag,mask=cl["parent"],witnesses=records,pivot_classes=int(nbs),nodes=int(nodes),
                status=ans,control_link=[list(e) for e in sorted(link)])

def main():
    out=HERE/"audit";out.mkdir(exist_ok=True)
    models=json.loads((BASE/"kostochka-18.json").read_bytes())
    tasks=[]
    for prefix,file in [("disjoint","classification.json"),("shared","shared-classes.json")]:
        for i,cl in enumerate(json.loads((HERE/file).read_bytes())["classes"]):
            tasks.append((f"{prefix}-{i:02d}",cl,models))
    with ThreadPoolExecutor(2) as pool:rows=list(pool.map(work,tasks))
    expected=set()
    for source,m in enumerate(models):
        P=edges(int(m["mask"],16))
        for t in TSSET-P:
            blockers=[]
            for v in set(range(N))-set(t):
                old=[tuple(sorted((*e,v))) for e in combinations(t,2)]
                if all(s in P for s in old):blockers.append(old)
            if len(blockers)==2:
                for f,g in product(*blockers):expected.add((source,t,tuple(sorted((f,g)))))
    seen=[(s["source"],tuple(s["t"]),tuple(sorted((tuple(s["f"]),tuple(s["g"])))))
          for r in rows for s in r["witnesses"]]
    assert len(seen)==405 and len(set(seen))==405 and set(seen)==expected
    result=dict(classes=len(rows),labelled_cases=len(seen),checked_quadruples_per_control=3876,
                sources_sha256=sha256((BASE/"kostochka-18.json").read_bytes()).hexdigest(),
                nodes=sum(r["nodes"] for r in rows),pivot_classes=sum(r["pivot_classes"] for r in rows),
                positive_control_sizes=dict(Counter(len(r["control_link"]) for r in rows)),records=rows)
    (out/"manifest.json").write_text(json.dumps(result,indent=2))
    print({k:v for k,v in result.items() if k!="records"})
if __name__=="__main__":main()
