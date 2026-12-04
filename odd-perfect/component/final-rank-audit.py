from pathlib import Path
import hashlib,json,re
from math import gcd,prod
from fractions import Fraction
H=Path(__file__).resolve().parent
factor=json.loads((H/'k8-fermat2/branch-certificate.json').read_text())
assert factor['prefix']==[3,5,17,257,65537] and factor['defect']==3
for key,digest in factor['sha256'].items():
    assert hashlib.file_digest((H/'k8-fermat2'/key).open('rb'),'sha256').hexdigest()==digest
assert (sum(factor['groups'].values()),factor['groups']['divisors'])==(7290,3315)
check=json.loads((H/'k8-17/coverage.json').read_text())
assert check['fourth_primes']==106 and check['fifth_primes']==11538 and check['generic_fifths']+check['middle_fifths']+check['geometric_fifths']+2==11538
assert check['other_branch']==factor['prefix']
for k in range(2,8):
    data=json.loads((H/f'support-{k}.json').read_text())
    for ss in data['supports']:
        assert ss['divisor_witness'] is not None
        ps=ss['support'];R=prod(ps);powers=ss['powers'];N=prod(t//p for p,t in zip(ps,powers))
        assert all(t>=2*R and t//p<2*R for p,t in zip(ps,powers))
        pivot=ps.index(ss['divisor_witness'])
        ssum=prod(((t//p if i==pivot else t)-1)//(p-1) for i,(p,t) in enumerate(zip(ps,powers)))
        assert ssum>=2*(N//ps[pivot])
source=['k8-17/coverage.py','k8-17/coverage.json','k8-fermat2/branch-certificate.json','k8-65539/audit.json','k8-257-middle/audit.json','k8-17-count/audit.json','k8-19/MANIFEST.json','k8-independent/MANIFEST.json','k8-17/geo-kernel-check.json','k8-17/independent-factors.json','k8-17/pratt-replay.log','k8-17/compare-factors.py','LocalFinite.kernel.json','LowRank.lean','SupportWeight.lean','FrozenReduction.lean','SecondExample.lean']
meta={'bound':'every primitive non-deficient integer with at most eight distinct primes has min(p^(v_p(N)+1)) < 2 rad(N)',
'method':'Lean generic reduction, direct unrestricted finite arithmetic enumeration for five through eight factors; rank eight is not a Lean theorem',
'candidate_counterexample_must_be_odd_and_have_at_least':9,'fourth_candidates':106,'fifth_candidates_after_257':11538,'last_branch':factor['terminal_totals'],
'other_sources':{k:hashlib.file_digest((H/k).open('rb'),'sha256').hexdigest() for k in source}}
(H/'rank-eight-certificate.json').write_text(json.dumps(meta,indent=2))
print(meta['last_branch'])
