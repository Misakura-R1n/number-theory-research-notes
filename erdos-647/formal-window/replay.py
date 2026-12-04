"""Replay locally authored modules against their imported Lean environments."""

import subprocess
import sys
import time

from build import HERE, LEAN, environment

MODULES = ["P647Reduction", "P647Wheel", "P647ContinuousWheel", "FormalCommon",
           "FormalGroup0", "FormalGroup1", "FormalGroup2", "FormalWindow"]
if __name__ == "__main__":
    env=environment()
    for name in sys.argv[1:] or MODULES:
        start=time.monotonic()
        run = subprocess.run([LEAN.with_name("leanchecker"+LEAN.suffix), "--verbose", name],
                             cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log=run.stdout.decode("utf8", errors="replace")
        (HERE/(name+".replay.log")).write_text(log, encoding="utf8")
        print(f"{name} {time.monotonic()-start:.1f}s exit={run.returncode}", flush=True)
        if run.returncode:
            print(log[-1500:])
            raise SystemExit(run.returncode)

