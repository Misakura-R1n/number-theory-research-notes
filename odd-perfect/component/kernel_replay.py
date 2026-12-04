"""Rebuild every local proof against the worktree lock and replay the final module."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
PROJECT = Path(os.environ["GOLDBACH_ROOT"]).resolve()
MODULES = ("Even", "PrimeDeletions", "FactorBounds", "Minimum", "Pivot", "Gain",
           "Bridge", "LimitBridge", "Threshold", "Construction", "FrozenReduction")
GAP_ID = "L-odd-perfect-blue-primitive-component-radical"
TASK_JSON = PROJECT / "research/problems/odd-perfect/routes/blue-factor-chains/tasks" / (GAP_ID + ".json")


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def main():
    statement = json.loads(TASK_JSON.read_text(encoding="utf8"))["statement"]
    source = (HERE / "FrozenReduction.lean").read_text(encoding="utf8").split("def frozen : Prop := ", 1)[1]
    if source.split("\n\ntheorem ", 1)[0] != statement:
        raise ValueError("The private frozen proposition no longer matches the task source.")
    toolchain = (PROJECT / "lean/lean-toolchain").read_text().strip()
    lake = Path(shutil.which("lake") or "lake")
    bins = subprocess.check_output([lake, "env", "lean", "--print-prefix"], cwd=PROJECT / "lean", text=True).strip()
    binaries = Path(bins) / "bin"
    exe = ".exe" if os.name == "nt" else ""
    env = os.environ.copy()
    env["PATH"] = str(lake.parent) + os.pathsep + env["PATH"]
    search_path = ("import os;from pathlib import Path;"
                   "print(os.pathsep.join(str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep)))")
    prefix = subprocess.check_output([lake, "env", sys.executable, "-c", search_path],
                                     cwd=PROJECT / "lean", env=env, text=True).strip()
    report = dict(toolchain=toolchain, target=GAP_ID, statement_sha256=hashlib.sha256(statement.encode()).hexdigest(),
                  lemma="PrimitiveComponent.frozen_iff_squarefree_test", modules={})
    with tempfile.TemporaryDirectory(prefix="primitive-component-kernel-") as temp:
        build = Path(temp)
        env["LEAN_PATH"] = str(build) + os.pathsep + prefix

        def run(args):
            result = subprocess.run(args, cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            output = result.stdout.decode("utf8", "replace")
            if result.returncode:
                raise RuntimeError(output)
            return output

        for name in MODULES:
            source = HERE / (name + ".lean")
            shutil.copyfile(source, build / source.name)
            output = run([binaries / ("lean" + exe), "-o", name + ".olean", source.name])
            report["modules"][name] = {"sha256": sha(source), "compiler_output": output.strip()}
            print("compiled", name, flush=True)
        script = build / "AxiomAudit.lean"
        script.write_text("import FrozenReduction\n#print axioms " + report["lemma"] + "\n", encoding="utf8")
        report["axioms"] = run([binaries / ("lean" + exe), script.name]).strip()
        if "sorryAx" in report["axioms"]:
            raise ValueError(report["axioms"])
        report["kernel_output"] = run([binaries / ("leanchecker" + exe), "--fresh", "-v", "FrozenReduction"]).strip()
    (HERE / "kernel-replay.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf8")
    print(report["axioms"], report["kernel_output"], sep="\n")


if __name__ == "__main__":
    main()
