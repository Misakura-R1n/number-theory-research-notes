from build_kostochka import HERE, combinations, json
import re

def verify():
    seeds=json.loads((HERE/"kostochka-18.json").read_text())
    assert len(seeds)==16 and len({p["canonical"] for p in seeds})==16
    ts=list(combinations(range(18),3))
    report=[]
    for i,entry in enumerate(seeds):
        mask=int(entry["mask"],16)
        E={t for j,t in enumerate(ts) if mask>>j&1}
        ruled=(HERE/f"rows-{i}.log").read_text().strip()
        assert ruled.startswith(f"pivotdata-{i}.txt maxdegree 10-17") and ruled.endswith("result UNSAT")
        fields=re.search(r"classes (\d+) nodes (\d+)",ruled)
        lines=(HERE/f"control-{i}.log").read_text().splitlines()
        assert lines[0].endswith("result SAT")
        words=lines[1].split()
        assert words[0]=="link" and len(words)==19
        adj=list(map(int,words[1:]))
        assert all(not (adj[j]>>j&1) for j in range(18))
        assert all((adj[a]>>b&1)==(adj[b]>>a&1) for a,b in combinations(range(18),2))
        F=E|{(a,b,18) for a,b in combinations(range(18),2) if adj[a]>>b&1}
        assert len(F)==573 and all(not all(t in F for t in combinations(q,3)) for q in combinations(range(19),4))
        report.append(dict(parent=i,colors=entry["rows_bottom_to_top"],pivot_classes=int(fields[1]),
                           nodes=int(fields[2]),control_edges=len(F),control_tetrahedra=0))
    result=dict(parents=16,verified_controls=16,quadruples_per_control=3876,
                total_pivot_classes=sum(x['pivot_classes'] for x in report),
                total_nodes=sum(x['nodes'] for x in report),records=report)
    (HERE/"extension-audit.json").write_text(json.dumps(result,indent=2),encoding="utf8")
    print({k:v for k,v in result.items() if k!="records"})

if __name__=="__main__":verify()
