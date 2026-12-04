"""Run Lean or leanchecker with this module directory and a prepared Mathlib installation."""
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
project = Path(os.environ["LEAN_PROJECT"]).resolve()
lake = shutil.which("lake")
if not lake:
    raise SystemExit("Install elan and put lake on PATH")
prefix = Path(subprocess.check_output([lake, "env", "lean", "--print-prefix"],
                                      cwd=project, text=True).strip())
script = ("import os;from pathlib import Path;"
          "print(os.pathsep.join(str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep)))")
paths = subprocess.check_output([lake, "env", sys.executable, "-c", script], cwd=project, text=True).strip()
env = dict(os.environ, LEAN_PATH=str(here) + os.pathsep + paths)
args = sys.argv[1:]
tool = "lean"
if args[:1] in (["--kernel"], ["--replay"]):
    tool = "leanchecker"
    args = args[1:]
binary = prefix / "bin" / (tool + (".exe" if os.name == "nt" else ""))
sys.exit(subprocess.run([binary, *args], cwd=here, env=env).returncode)
