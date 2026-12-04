from pathlib import Path
import sys,json,hashlib,subprocess
P=Path(__file__).resolve().parent
run=lambda args:subprocess.run([sys.executable,str(P/'local_finite_compile.py'),*args],cwd=P,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True,encoding='utf-8')
version=run(['--version']).stdout.strip()
compile=run(['-o','SecondExample.olean','SecondExample.lean'])
assert not compile.stdout.strip(),compile.stdout
axioms=run(['SecondAxioms.tmp.lean']).stdout
assert axioms.count('[propext, Classical.choice, Quot.sound]')==3
replay=run(['--replay','--fresh','-v','SecondExample'])
z=next(v for v in json.loads((P/'k8-17/optimal-small-examples.json').read_text()) if v['S'][-1]==148727)
z.update(kernel_exit=replay.returncode,kernel_output=replay.stdout.strip(),toolchain=version,axiom_report=axioms.splitlines(),source_sha256=hashlib.sha256((P/'SecondExample.lean').read_bytes()).hexdigest())
(P/'SecondExample.kernel.json').write_text(json.dumps(z,indent=2)+'\n')
print(z['toolchain'],z['kernel_output'],z['kernel_exit'],z['source_sha256'])

