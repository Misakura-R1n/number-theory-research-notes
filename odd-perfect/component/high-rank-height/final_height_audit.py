"""Validate rank coverage, all independent terminal controls and the source/result manifest."""
from pathlib import Path
from hashlib import sha256
from math import prod
import json,re,sys
P=Path(__file__).resolve().parent

def parse(path,X,expected,full=True):
    text=(P/path).read_text(encoding='utf-8-sig')
    lines=text.strip().splitlines()
    head=lines[0].split()
    assert head[0]=='BEGIN' and int(head[1])==X and int(head[2])==min(expected),(path,head)
    if full:assert lines[-1]==f'COMPLETE {X}',path
    data={}
    assert not any(x.startswith('SUPPORT ') for x in lines),path
    for line in lines[1:]:
        if line.startswith('COMPLETE '):continue
        words=line.split();assert words[0]=='RANK' and len(words)%2==0
        k=int(words[1]);assert k not in data
        row={words[i]:(float(words[i+1]) if words[i]=='seconds' else int(words[i+1])) for i in range(2,len(words),2)}
        assert row['supports']==0 and row['integral']==0
        data[k]=row
    assert sorted(data)==list(expected),(path,sorted(data),expected)
    return dict(sieve_bound=int(head[3]),ranks=data)

odd=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
def ranks(X):
    return range(9,max(i for i in range(1,21) if prod(odd[:i])<=X)+1)
def digest(p):return sha256((P/p).read_bytes()).hexdigest()
def main():
    quick='--partition' in sys.argv
    runs={}
    plans=[(18,'x18.log'),(20,'x20.log'),(22,'x22.log'),(22,'x22-suffix.log'),(22,'x22-totient-64.log'),(24,'x24-suffix.log'),(24,'x24-totient.log'),(24,'x24-lattice.log')]
    if not quick:plans.append((26,'x26-totient.log'))
    if (P/'x24-product.log').read_text().strip().endswith('COMPLETE '+str(10**24)):plans.append((24,'x24-product.log'))
    for e,name in plans:runs[name]=parse(name,10**e,ranks(10**e))
    X=10**26
    for lo,hi in [(11,11),(12,12),(13,18)]:
        name=f'x26-{lo}-{hi}.log';runs[name]=parse(name,X,range(lo,hi+1))
    if quick:
        text=(P/'x26-totient.log').read_text().splitlines()
        top=[l for l in text if l.startswith('RANK 9 ') or l.startswith('RANK 10 ')]
        assert len(top)==2
        outpath='x26-first-two-extract.log'
        (P/outpath).write_text('\n'.join([text[0],*top])+'\n',encoding='ascii')
        runs[outpath]=parse(outpath,X,range(9,11),False)
        active={**runs[outpath]['ranks']}
    else:active={**runs['x26-totient.log']['ranks']}
    differences={}
    for lo,hi in [(11,11),(12,12),(13,18)]:
        rows=runs[f'x26-{lo}-{hi}.log']['ranks']
        for k,row in rows.items():
            if not quick:
                delta={name:[active[k][name],v] for name,v in row.items() if name!='seconds' and active[k][name]!=v}
                if delta:differences[k]=delta
            active[k]=row
    assert sorted(active)==list(ranks(X))
    keys=json.loads((P/'key-examples.json').read_text())
    assert [(w['R'],w['failing_2R']) for w in keys if not w['failing_R']]==[(5187,[3,19]),(1141967133868035,[3,117163])]
    assert 'EUCLID 705343 5339557' in (P/'lattice-audit.log').read_text()
    assert 'synthetic_exact_suffix_instances 1483 recovered_outputs 1483' in (P/'suffix-audit.log').read_text()
    brute=json.loads((P/'brute-height.json').read_text())['exhaustive']
    assert [r['all_full_radicals'] for r in brute]==[803144,2158]
    digest_paths=list(runs)+['radical.cpp','radical-fast-first.cpp','radical-fast.cpp','radical-product.cpp','radical-lattice.cpp','radical-suffix.cpp','radical-totient.cpp','lattice-audit.cpp','lattice-audit.log','suffix-audit.cpp','suffix-audit.log','brute_height.py','brute-height.json','check_examples.py','key-examples.json','final_height_audit.py','高秩根基核验.md','边界与整型审计.md','../rank-eight-certificate.json']
    report=dict(max_radical=X,complete_rank_interval=[9,18],counterexample_supports=0,prior_rank_result='../rank-eight-certificate.json',all_rank_threshold='R > 10^26',counterexample_detected=False,computational_scope='finite exact integer search, with prior low-rank result; no claimed Lean checking of the high-rank enumeration',first_excluded_odd_primorial=prod(odd[:19]),per_rank=active,independent_shard_counter_differences=differences,runs=runs,sha256={n:digest(n) for n in digest_paths})
    outfile='height-certificate-partition.json' if quick else 'height-certificate.json'
    (P/outfile).write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    assert all(digest(n)==h for n,h in report['sha256'].items())
    print(outfile,sorted(active),len(report['sha256']),'files',digest(outfile))
if __name__=='__main__':main()
