"""Test new 405 cores at the richest 18-point extensions, and send actual new parents to 19."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from collections import Counter
import json,subprocess,sys
HERE=Path(__file__).resolve().parent;BASE=HERE.parent
sys.path.insert(0,str(BASE));sys.path.insert(0,str(BASE/'maximal484'))
import project17
from run import raw_links
from project_ends import saturate
from nearby_links import write_input,edges,models
known486={int(x['canonical'],16) for x in models}
def token(raw):return sha256(format(raw,'x').encode()).hexdigest()
def terminal(raw):
    sat,extra=saturate(raw)
    if sat in known486:return {'kind':'known486','maximal':format(sat,'x')}
    h=token(sat);dst=HERE/'terminals';dst.mkdir(exist_ok=True);record=dst/(h+'.json')
    prior=BASE/'project17-terminations'/(h+'.json')
    for f in (prior,record):
        if f.exists():
            m=json.loads(f.read_text());assert m['mask']==format(sat,'x')
            if m['answer']!='UNKNOWN':return {'kind':m['answer'],'ref':str(f)}
    inp=dst/(h+'.txt');write_input(sat,inp)
    q=subprocess.check_output([BASE/'general_pivot.exe',inp,'574','2000000000'],text=True).splitlines()
    ans,classes,nodes=q[0].split();m={'mask':format(sat,'x'),'answer':ans,'classes':int(classes),'nodes':int(nodes),'input':sha256(inp.read_bytes()).hexdigest()}
    if ans=='SAT':
        graph=edges(sat);rows=list(map(int,q[1].split()))
        for a,b in combinations(range(18),2):
            assert (rows[a]>>b&1)==(rows[b]>>a&1)
            if rows[a]>>b&1:graph.add((a,b,18))
        assert len(graph)==574 and all(any(t not in graph for t in combinations(vs,3)) for vs in combinations(range(19),4))
        m['edges']=sorted(graph);(HERE/'validated-19-counterexample.json').write_text(json.dumps(m));print('VALIDATED19',record,flush=True)
    record.write_text(json.dumps(m,separators=(',',':')))
    return {'kind':ans,'ref':str(record)}
def project(mask,level):
    folder=HERE/'projections';folder.mkdir(exist_ok=True);dst=folder/f'{level}-{token(mask)}.json'
    if dst.exists():
        r=json.loads(dst.read_text());assert r['source']==format(mask,'x')
        if r['complete'] and all(t['kind']!='UNKNOWN' for t in r['terminal']):return r
    if level==485:r=project17.enumerate_input(mask,485,2**62)
    else:
        nodes,links=raw_links(mask,False)
        root=project17.cat18.encode(project17.cat17.as_set(mask))
        raw={project17.cat18.canon(root|sum(bit for a,b,bit in project17.pair_ids if col[a]>>b&1)) for col in links}
        r=dict(source=format(mask,'x'),total=484,complete=True,nodes=nodes,models=len(links),children=[format(x,'x') for x in sorted(raw)])
    r['terminal']=[terminal(int(s,16)) for s in r['children']]
    tmp=dst.with_suffix('.tmp');tmp.write_text(json.dumps(r,separators=(',',':')));tmp.replace(dst)
    return r
def main(cap,levels):
    records=[json.loads(l) for l in (HERE/'new.jsonl').read_text().splitlines()][:cap]
    for level in levels:
        stats=Counter()
        for i,j in enumerate(records):
            q=project(int(j['mask'],16),level);stats['seeds']+=1;stats['models']+=q['models'];stats['classes']+=len(q['children'])
            stats.update(t['kind'] for t in q['terminal'])
            if (i+1)%100==0 or i+1==len(records):print(level,dict(stats),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),list(map(int,sys.argv[2:])))
