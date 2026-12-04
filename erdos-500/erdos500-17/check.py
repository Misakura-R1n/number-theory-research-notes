"""Run checks in a Mathlib checkout. Set MATHLIB_PROJECT or run from its root."""
from pathlib import Path
import os
import subprocess
import sys

home = Path(__file__).resolve().parent
project = Path(os.environ.get('MATHLIB_PROJECT', Path.cwd())).resolve()
if not (project / 'lean-toolchain').is_file():
    sys.exit('Set MATHLIB_PROJECT to a Lean 4.36.0 project with Mathlib.')
paths = subprocess.check_output(
    ['lake', 'env', sys.executable, '-c', "import os; print(os.environ['LEAN_PATH'])"],
    cwd=project, text=True).strip()
resolved = [str((project / part).resolve()) for part in paths.split(os.pathsep) if part]
env = dict(os.environ, LEAN_NUM_THREADS='1',
           LEAN_PATH=os.pathsep.join([str(home), str(home.parent / 'erdos500-14'), *resolved]))
if len(sys.argv) < 2:
    sys.exit('Provide Lean arguments or --kernel followed by leanchecker arguments.')
kernel = sys.argv[1] == '--kernel'
tool = 'leanchecker' if kernel else 'lean'
args = ['-v', *sys.argv[2:]] if kernel else ['-j2', *sys.argv[1:]]
# Resolve the pinned executable through the project, while keeping file arguments
# relative to the proof directory as in the original replay instructions.
prefix = Path(subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'],
                                      cwd=project, text=True).strip())
program = prefix / 'bin' / (tool + ('.exe' if os.name == 'nt' else ''))
sys.exit(subprocess.run([program, *args], cwd=project if kernel else home, env=env).returncode)
