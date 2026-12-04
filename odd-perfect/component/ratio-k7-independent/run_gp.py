from pathlib import Path
import subprocess
d=Path(__file__).resolve().parent
gp='gp'
r=subprocess.run([gp,'-fq'],input=(d/'enumerate.gp').read_bytes().replace(b'\r',b''),capture_output=True)
assert r.returncode==0 and b'***' not in r.stderr,(r.returncode,r.stderr)
assert r.stdout.splitlines()[-1].startswith(b'DONE ')
(d/'supports.log').write_bytes(r.stdout)
print(r.stdout.splitlines()[-1])
