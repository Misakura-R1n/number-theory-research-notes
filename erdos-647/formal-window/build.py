import os
import shutil
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PROJECT = Path(os.environ["GOLDBACH_LEAN_PROJECT"]).resolve()
LAKE = shutil.which("lake") or str(Path.home()/".elan"/"bin"/("lake.exe" if os.name == "nt" else "lake"))
PREFIX = Path(subprocess.check_output([LAKE, "env", "lean", "--print-prefix"], cwd=PROJECT, text=True).strip())
LEAN = PREFIX/"bin"/("lean.exe" if os.name == "nt" else "lean")


def environment():
    val = subprocess.check_output([LAKE, "env", sys.executable, "-c", "import os;print(os.environ['LEAN_PATH'])"],
                                  cwd=PROJECT, text=True).strip()
    paths = [str((PROJECT/entry).resolve()) for entry in val.split(os.pathsep) if entry]
    return dict(os.environ, LEAN_PATH=os.pathsep.join([str(HERE), str(HERE.parent), *paths]))


def compile_one(name, env):
    source = HERE/(name+".lean")
    if name == "P647ContinuousWheel":
        source = HERE.parent/"continuous-audit"/(name+".lean")
    elif not source.is_file():
        source = HERE.parent/(name+".lean")
    started = time.monotonic()
    result = subprocess.run([LEAN, "-R", str(source.parent), "-o", str(HERE/(name+".olean")), str(source)],
                            cwd=source.parent, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = result.stdout.decode("utf8", errors="replace")
    (HERE/(name+".log")).write_text(log, encoding="utf8")
    print(f"{name} {time.monotonic()-started:.1f}s exit={result.returncode}", flush=True)
    if result.returncode:
        print(log[-3000:], flush=True)
        raise SystemExit(result.returncode)


if __name__ == "__main__":
    env = environment()
    for name in sys.argv[1:]:
        compile_one(name,env)

