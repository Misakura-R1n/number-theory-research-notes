"""Replay an archived merged file in a temporary directory, using a pinned checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
TOPICS = {
    "cubic": ("cubic-sumset-20261204", "CubicSumsetVerified"),
    "erdos91": ("erdos91-20261204", "Erdos91Verified"),
    "hecke": ("hecke-frame-20261204", "RedTeamAHeckeMomentShadow"),
}


def verified_copy(source, destination, digest):
    data = source.read_bytes()
    # Git may apply the checkout's newline convention to text files.
    for variant in (data, data.replace(b"\r\n", b"\n"), data.replace(b"\r\n", b"\n").replace(b"\n", b"\r\n")):
        if hashlib.sha256(variant).hexdigest() == digest:
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(variant)
            return
    raise ValueError(f"Source digest mismatch for {source.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("topic", choices=TOPICS)
    parser.add_argument("lean_project", type=Path, help="lean/ of the pinned public checkout")
    args = parser.parse_args()
    project = args.lean_project.resolve()
    folder, name = TOPICS[args.topic]
    receipt = json.loads((HERE / folder / "kernel.json").read_bytes())
    raw = subprocess.check_output(
        ["lake", "env", sys.executable, "-c",
         "import json, os, shutil; print(json.dumps([shutil.which('lean'),shutil.which('leanchecker'),os.environ['LEAN_PATH']]))"],
        cwd=project, text=True)
    lean, checker, lean_path = json.loads(raw)
    if not lean or not checker:
        raise RuntimeError("Install the Lean 4.36.0 toolchain with leanchecker")
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.36.0," not in version:
        raise RuntimeError(version.strip())
    # Lake may list project paths relative to the project working directory.
    paths = [str((project / entry).resolve()) for entry in lean_path.split(os.pathsep) if entry]
    with tempfile.TemporaryDirectory(prefix="lean-replay-") as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), *paths]))
        deps = dict(receipt.get("community_dependencies", {}))
        for short, digest in receipt.get("community_source_sha256", {}).items():
            deps["Conjectures.Goldbach." + short] = digest
        # The Cuts module imports the Farey module.
        ordered = sorted(deps, key=lambda module: ("Conjectures.Cuts." in module, module))
        for module in ordered:
            relative = Path(*module.split(".")).with_suffix(".lean")
            verified_copy(project / relative, build / relative, deps[module])
            subprocess.run([lean, "-o", relative.with_suffix(".olean"), relative], cwd=build, env=env, check=True)
        source = Path(name + ".lean")
        verified_copy(HERE / folder / source, build / source, receipt["source_sha256"])
        subprocess.run([lean, "-o", source.with_suffix(".olean"), source], cwd=build, env=env, check=True)
        subprocess.run([checker, "-v", name], cwd=build, env=env, check=True)


if __name__ == "__main__":
    main()
