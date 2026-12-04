"""Produce an exact finite Hall certificate for the private-preserving matching model."""
from pathlib import Path
from collections import Counter
import json,networkx as nx
HERE=Path(__file__).resolve().parent
rows=json.loads((HERE/'exchange-options.json').read_text())
assert all(row['hull'] is not None for row in rows)
labels={i:{d for d,r in row['labels']} for i,row in enumerate(rows)}
graph=nx.Graph()
graph.add_edges_from((~i,d) for i,ds in labels.items() for d in ds)
left={~i for i in labels}
matching=nx.bipartite.maximum_matching(graph,top_nodes=left)
unmatched=[~i for i in labels if ~i not in matching]
S=set(unmatched);N=set();queue=unmatched.copy()
for i in queue:
    for d in graph[i]:
        if d in N:continue
        N.add(d);j=matching[d]
        if j not in S:queue.append(j);S.add(j)
assert len(S)-len(N)==len(unmatched)
def neighborhood(s):return set().union(*(labels[~i] for i in s))
assert N==neighborhood(S)
# Delete balanced leaves while preserving the certified deficiency.
for i in sorted(S,key=lambda j:-rows[~j]['m']):
    T=S-{i};V=neighborhood(T)
    if len(T)-len(V)==len(unmatched):S=T;N=V
assert N==neighborhood(S) and len(S)-len(N)==len(unmatched)
record={'tokens':len(rows),'max_single_assignments':len(matching)//2,'deficiency':len(unmatched),
        'obstructing_tokens':[[rows[~i]['side'],rows[~i]['m'],rows[~i]['hull'][0]] for i in sorted(S,reverse=True)],
        'available_labels':sorted(N)}
(HERE/'one-for-one-hall.json').write_text(json.dumps(record,indent=2),encoding='utf8')
print(len(rows),len(matching)//2,len(unmatched),len(S),len(N),flush=True)
