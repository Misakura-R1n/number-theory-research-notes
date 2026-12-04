"""Replay orbit coverage and all integer certificates, then verify archived DRAT proofs."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from collections import Counter
import gzip,json,sys,subprocess
from fixed_color_cover import ROOT,Core,T
from complete_color import replay,formula
from special_color import Special
from audit_special import main as audit_integer

def check(cnf,drat,proof,cnf_hash,proof_hash,clauses,checker):
    nv=max(abs(x) for row in clauses for x in row)
    data=(f'p cnf {nv} {len(clauses)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in clauses)).encode()
    assert sha256(data).hexdigest()==cnf_hash and sha256(proof).hexdigest()==proof_hash
    cnf.write_bytes(data);drat.write_bytes(proof)
    res=subprocess.run([checker,cnf,drat],capture_output=True,timeout=600)
    assert b's VERIFIED' in res.stdout,res.stdout[-1000:]

def main(scope):
    checker=ROOT/'../../erdos500-14/cert-chain-3-14/drat-trim.exe'
    corehex=(ROOT/'../../erdos500-17/level-16.txt').read_text().splitlines()[0]
    h=int(corehex,16);g=Core(h);s=Special(h);folder=ROOT/'color-covers';proofdir=ROOT/'special-drat'
    ordinary=Counter();special=Counter();sample=Counter()
    def enabled(kind):
        sample[kind]+=1
        return scope=='all' or (scope=='sample' and sample[kind]<=3)
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'case.cnf';drat=Path(tmp)/'proof.drat'
        pfiles={(lab,a,b,c):(ch,ph) for lab,a,b,c,m,ch,ph,k in json.loads((folder/'proofs-0.json').read_text())}
        for lab in ['448','457','466','556']:
            labels=tuple(map(int,lab));expected={(A,B,C):m for A,B,C,m in g.color_orbits(labels)}
            for line in gzip.open(folder/f'0-{lab}.jsonl.gz','rt'):
                a,b,c,m,w=json.loads(line);assert expected.pop((a,b,c))==m
                if w is not None:
                    replay(g.edges,(a,b,c),w);ordinary['integer']+=1;continue
                ch,ph=pfiles.pop((lab,a,b,c))
                proof=gzip.decompress((folder/f'proof-0-{lab}-{a}-{b}.drat.gz').read_bytes())
                assert sha256(proof).hexdigest()==ph
                if enabled('ordinary'):
                    clauses,_=formula(g.edges,(a,b,c),None);check(cnf,drat,proof,ch,ph,clauses,checker)
                ordinary['drat']+=1
            assert not expected
        assert not pfiles and ordinary=={'integer':657,'drat':53}
        values=audit_integer(0);assert all(x['covered'] for x in values.values())
        for lab in ['449','458','467','557','566']:
            sizes=tuple(map(int,lab));expected={(z,a,b,c):m for z,a,b,c,m in s.classes(sizes)}
            rows={}
            for line in (folder/f'special-0-{lab}.jsonl').read_text().splitlines():
                row=json.loads(line);rows[tuple(row[:4])]=row
            for key,row in rows.items():
                assert expected.pop(key)==row[4]
                if row[5]=='linear':special['integer']+=1;continue
                kind={'cover-unsat':'cover','actual-unsat':'actual'}[row[5]]
                stem=f'0-{lab}-'+('-'.join(map(str,key)))+'-'+kind
                receipt=json.loads((proofdir/(stem+'.json')).read_text());zipped=(proofdir/(stem+'.drat.gz')).read_bytes()
                assert sha256(zipped).hexdigest()==receipt['zip']
                proof=gzip.decompress(zipped);assert sha256(proof).hexdigest()==receipt['proof']
                if enabled(kind):
                    clauses=s.sat(s.data(*key),kind=='actual',0,assemble_only=True)
                    check(cnf,drat,proof,receipt['cnf'],receipt['proof'],clauses,checker)
                special[kind]+=1
            assert not expected
        assert special=={'integer':2820,'cover':2434,'actual':65}
    result=dict(core=corehex,regular=ordinary,exceptional=special,orbits=sum(ordinary.values())+sum(special.values()),
                independent_drat_on_creation=sum(sample.values()),additional_recheck=scope)
    if scope in ('all','sample'):(ROOT/'standard-summary.json').write_text(json.dumps(result,indent=2))
    print(json.dumps(result,separators=(',',':')))
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else 'all')
