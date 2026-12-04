"""Rigorously replay the expensive two-prime leaves listed by tail.c."""
import argparse
from collections import Counter
import hashlib
import gzip
from itertools import chain
import json
from pathlib import Path
import subprocess
import time

GP_BINARY='gp'
HERE=Path(__file__).resolve().parent

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('label')
    ap.add_argument('start',type=int)
    ap.add_argument('stop',type=int)
    ap.add_argument('--p4',type=int,nargs=2,default=(263,353))
    ap.add_argument('--cap',type=int,default=0)
    ap.add_argument('--save-factors',action='store_true')
    ap.add_argument('--inputs',nargs='+',default=['medium-deferred.txt','wide-deferred.txt'])
    args=ap.parse_args()
    rows=[]
    for f in args.inputs:
        for line in (HERE/f).read_text().splitlines():
            row=tuple(map(int,line.split()))
            if args.p4[0]<=row[0]<=args.p4[1] and row[-1]>args.cap:rows.append(row)
    rows=sorted(rows)[args.start:args.stop]
    code=(HERE/'factor.gp').read_text()
    if args.save_factors:
        code=code.replace('done++;','print("FACTOR ",[u,v,w,vector(matsize(f)[1],j,[f[j,1],f[j,2]])]);done++;')
    commands=''.join('go('+','.join(map(str,r[:5]))+');\n' for r in rows)
    gp_input=(code+commands+'print("VERIFIED ",done," ",num," ",maxN);\nquit()\n').encode('ascii')
    start=time.monotonic()
    cmd=[GP_BINARY,'-fq']
    p=subprocess.run(cmd,input=gp_input,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    out=p.stdout.decode('utf8',errors='replace')
    logs=out.splitlines(); summary=logs[-1].split() if logs else []
    if p.returncode or len(summary)!=4 or summary[0]!='VERIFIED' or int(summary[1])!=len(rows):
        raise RuntimeError((p.returncode,out[-2000:],p.stderr[-2000:]))
    if b'***' in p.stderr.replace(b'***   Warning: new maximum stack size = 256000000 (244.141 Mbytes).',b'') or sum(l.startswith('HIT ') for l in logs)!=int(summary[2]):
        raise RuntimeError(p.stderr[-1500:])
    data=dict(rows=len(rows),p4=dict(Counter(r[0] for r in rows)),first=rows[0] if rows else None,last=rows[-1] if rows else None,
              inputs=args.inputs,p4range=args.p4,slice=[args.start,args.stop],cap=args.cap,
              sha256=hashlib.sha256(commands.encode()).hexdigest(),elapsed=round(time.monotonic()-start,3),
              supports=int(summary[2]),maxN=int(summary[3]),hits=[l for l in logs if l.startswith('HIT ')])
    if args.save_factors:
        factors=[l[7:] for l in logs if l.startswith('FACTOR ')]
        if len(factors)!=len(rows):raise RuntimeError('missing factors')
        proofs=('\n'.join(factors)+'\n').encode()
        (HERE/f'{args.label}-factors.jsonl.gz').write_bytes(gzip.compress(proofs,mtime=0))
        data['factor_sha256']=hashlib.sha256(proofs).hexdigest()
    (HERE/f'{args.label}.json').write_text(json.dumps(data,indent=2)+'\n')
    print(args.label,data['rows'],data['elapsed'],data['supports'],flush=True)

if __name__=='__main__': main()


