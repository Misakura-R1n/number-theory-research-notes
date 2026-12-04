import importlib.util, json, sys, time
from pathlib import Path
import sympy
ROOT=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('g',ROOT/'fermat-gpu.py');gpu=importlib.util.module_from_spec(sp);sp.loader.exec_module(gpu)
def run(label):
    row=json.loads((ROOT/(label+'-results.json')).read_text())
    ts=[int(t) for t in (ROOT/(label+'-raw.txt')).read_text().split()]
    B=row['B']; g=gpu.Fermat(); kept=ts; rounds=[]; t0=time.perf_counter()
    for j in row['mandatory_prime_shifts']:
        if not kept:break
        ns=[B*t//j-1 for t in kept]
        flags=g.flags(ns);kept=[t for t,f in zip(kept,flags) if f]
        rounds.append([j,len(kept)])
    seconds=time.perf_counter()-t0
    t1=time.perf_counter()
    cpu=[t for t in ts if all(sympy.isprime(B*t//j-1) for j in row['mandatory_prime_shifts'])]
    tseconds=time.perf_counter()-t1
    assert set(cpu)==set(h['t'] for h in row['hits']) and set(cpu)<=set(kept)
    res=dict(label=label,input_count=len(ts),rounds=rounds,fermat_survivors=kept,exact_true_prime_tuples=cpu,gpu_seconds=seconds,cpu_seconds=tseconds)
    (ROOT/(label+'-fermat-audit.json')).write_text(json.dumps(res,indent=2)+'\n',encoding='utf8')
    print(label,len(ts),rounds,'true',len(cpu),'GPU',seconds,'CPU',tseconds)
if __name__=='__main__':run(sys.argv[1])
