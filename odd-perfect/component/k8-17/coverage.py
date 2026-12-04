"""Account for every fourth and fifth prime in the final rank-eight branch."""
import json,hashlib,re
from math import gcd,isqrt,prod
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
def read(p):return json.loads((HERE/p).read_text(encoding='utf-8-sig'))
def primes(n):
    mark=bytearray([1])*(n+1);mark[:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if mark[p]:mark[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if mark[p]]
def stat(name):
    return {k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',(HERE/name).read_text(encoding='utf-8-sig'))}
def manifest(dir):
    for path,dig in json.loads((dir/'MANIFEST.json').read_text()).items():
        assert hashlib.file_digest((dir/path).open('rb'),'sha256').hexdigest()==dig,(dir,path)

pall=primes(262144)
fourths={p for p in pall if 257<=p<1281 and 255*p**5>256*(p-1)**5 and 3%gcd(255*p,256*(p-1))==0}
ordinary={}
for name in ('middle17.log','upper17.log'):
    log=(HERE/name).read_text(encoding='utf-8-sig')
    assert 'SUPPORT' not in log and 'error' not in log.lower()
    for line in log.splitlines():
        if line.startswith('DONE '):
            match=re.fullmatch(r'DONE \[3, 5, 17, (\d+)\] nodes=(\d+) pairs=(\d+) direct=(\d+) trace=(\d+) factored=(\d+) solutions=0',line)
            assert match,line
            p,*numbers=map(int,match.groups())
            assert p not in ordinary;ordinary[p]=numbers
assert fourths==set(ordinary)|{257,263,269,353}
for folder in ('k8-17-count','k8-19','k8-257-middle'):manifest(ROOT/folder)
eligible={}
F=65536;R=65535
for q in pall:
    if q<=65536 or R*q**4<=F*(q-1)**4:continue
    P=R*q;B=F*(q-1);g=B-P
    if 3%gcd(P,B):continue
    lo=max(q+1,B//g+1);hi=(3*B-1)//g
    if hi>=lo:eligible[q]=(lo,hi)
parts={}
for bb in ('10000','40000','100000','300000','1000000','3000000','12000000','50000000','deep'):
    rows=[list(map(int,l.split())) for l in (HERE/f'257-{bb}.txt').read_text().splitlines()]
    assert all(t==257 and eligible[q]==(lo,hi) for t,q,lo,hi in rows)
    parts[bb]={r[1] for r in rows}
    assert len(parts[bb])==len(rows)
assert sum(map(len,parts.values()))==len(eligible)==11538 and set.union(*parts.values())==set(eligible)
direct=set()
for bb in ('10000','40000','100000','300000','1000000'):
    info=stat(f'band{bb}.log')
    assert info['prefixes']==len(parts[bb])
    with (HERE/f'band{bb}-deferred.txt').open() as f:assert sum(1 for _ in f)==info['deferred']
    with (HERE/f'band{bb}-hits.txt').open() as f:ls=[list(map(int,l.split())) for l in f]
    assert len(ls)==info['hits']
    for row in ls:
        assert row==[257,93097,342757,625063,279529240735367] and row[-1]==7*39932748676481
    direct.update(parts[bb])
assert len(direct)==10914
middle=parts['3000000']|parts['12000000']|parts['50000000']
assert len(middle)==607
cent=read('../k8-257-middle/audit.json')
assert sum(z['number'] for z in cent['bands'])==len(middle) and cent['totals']['deferred']==20307
for q in parts['deep']-{65537,65539}:
    label=f'easy{q}'+('-100000' if q==65543 else '')
    st=stat(label+'.log')
    assert st['hits']==st['deferred']==0 and (HERE/(label+'-hits.txt')).stat().st_size==0
    assert (HERE/f'geo-{q}-12-sharp4.json').is_file()
facts=read('independent-factors.json')
assert facts['leaves']==480461
assert all(w%d==0 and 1<d<w for w,d in (z['composite'] for z in facts['integer_pairs']))
assert 'verified 1852367 covering 836513 factor primes' in (HERE/'pratt-replay.log').read_text(encoding='utf-8-sig')
a39=read('../k8-65539/audit.json')
assert a39['wheel'].endswith('integral=0') and a39['trace'].endswith('integral=0') and a39['factor'].endswith(' 0 0 0')
report=dict(fourth_primes=len(fourths),ordinary_fourths=len(ordinary),ordinary_primality_leaves=sum(v[1] for v in ordinary.values()),
   three_special_fourths=[263,269,353],fifth_primes=len(eligible),generic_fifths=len(direct),middle_fifths=len(middle),geometric_fifths=15,
   unit_gap_65539=True,other_branch=[3,5,17,257,65537],parent_factor_records=facts['leaves'],parent_distinct_factor_primes=facts['distinct_factor_primes'])
(HERE/'coverage.json').write_text(json.dumps(report,indent=2))
print(report)
