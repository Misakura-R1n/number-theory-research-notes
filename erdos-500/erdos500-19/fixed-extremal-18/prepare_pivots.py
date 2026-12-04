from build_kostochka import HERE, igraph, combinations, json

for number,parent in enumerate(json.loads((HERE/"kostochka-18.json").read_text())):
    ts=list(combinations(range(18),3))
    E={e for i,e in enumerate(ts) if int(parent["mask"],16)>>i&1}
    comp=[e for e in ts if e not in E]
    g=igraph.Graph(18+len(comp),[(x,18+i) for i,t in enumerate(comp) for x in t])
    outs=[]
    seen=set()
    for v in range(18):
        if v in seen:continue
        front=[v];seen.add(v)
        while front:
            u=front.pop()
            for q in parent["auto"]:
                if q[u] not in seen:seen.add(q[u]);front.append(q[u])
        cols=[0]*18+[1]*len(comp);cols[v]=2
        perms=[q[:18] for q in g.automorphism_group(color=cols)]
        for p in perms:
            assert p[v]==v and {tuple(sorted(p[i] for i in t)) for t in E}==E
        outs.append((v,perms))
    raw=[parent["mask"],str(len(outs))]
    for v,perms in outs:
        raw.append(f"{v} {len(perms)}")
        raw.extend(" ".join(map(str,p)) for p in perms)
    (HERE/f"pivotdata-{number}.txt").write_text("\n".join(raw)+"\n",encoding="ascii")
