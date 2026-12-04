from pathlib import Path
import gzip,subprocess
base=Path(__file__).resolve().parent
src=(base/'enumerate.gp').read_text()
needle='my(Z=divisors(f));'
assert src.count(needle)==1
src=src.replace(needle,'print("F ",[S,k,d,vector(matsize(f)[1],j,[f[j,1],f[j,2]])]);'+needle)
gp='gp'
p=subprocess.run([gp,'-fq'],input=src.encode(),capture_output=True)
assert p.returncode==0 and b'***' not in p.stderr
fs=[s[2:] for s in p.stdout.splitlines() if s.startswith(b'F ')]
other=[s for s in p.stdout.splitlines() if not s.startswith(b'F ')]
assert other==(base/'supports.log').read_bytes().splitlines()
(base/'tail-factors.jsonl.gz').write_bytes(gzip.compress(b'\n'.join(fs)+b'\n',mtime=0))
print('signed factorizations',len(fs))
