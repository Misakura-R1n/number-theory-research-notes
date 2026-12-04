import hashlib
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
WIDTH = 10 ** 19
BASE = 10 ** 22


def validate(folder, metadata):
    data = (folder / "candidates.txt").read_bytes()
    if hashlib.sha256(data).hexdigest() != metadata["sha256_lf"]:
        raise ValueError("candidate digest differs from search output")
    hits = list(map(int, data.splitlines()))
    low, high = metadata["low"], metadata["low"] + metadata["width"]
    if (len(hits) != metadata["rough"] or hits != sorted(set(hits)) or
            any(not low < n <= high for n in hits)):
        raise ValueError("candidate count, ordering, or interval mismatch")


def run_block(index):
    low = BASE + index * WIDTH
    high = low + WIDTH
    folder = HERE / "windows" / f"{low}-{high}"
    folder.mkdir(parents=True, exist_ok=True)
    marker = folder / "done.json"
    if marker.exists():
        metadata = json.loads(marker.read_text(encoding="ascii"))
        if metadata["low"] != low or metadata["width"] != WIDTH or metadata["rough"] < 0:
            raise ValueError("saved marker has different coordinates")
        validate(folder, metadata)
        return metadata
    temp = folder / "candidates.part"
    completed = subprocess.run([sys.executable, str(HERE / "continuous_fast.py"), str(low),
                                str(WIDTH), "--batch-log", "30", "--out", str(temp)],
                               check=True, capture_output=True, text=True)
    metadata = json.loads(completed.stdout)
    if metadata["low"] != low or metadata["width"] != WIDTH:
        raise ValueError("worker returned different coordinates")
    temp.replace(folder / "candidates.txt")
    validate(folder, metadata)
    metadata.update(high=high, left_open=True, right_closed=True,
                    prime_min=23, prime_max=65521,
                    shifts=[1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24])
    tempmarker = folder / "done.part"
    tempmarker.write_text(json.dumps(metadata, indent=2) + "\n", encoding="ascii")
    tempmarker.replace(marker)
    return metadata


if __name__ == "__main__":
    for idx in range(1, 10):
        row = run_block(idx)
        print(idx, row["low"], row["high"], row["rough"], row["seconds"], row["sha256_lf"], flush=True)
