"""Verify the listed bytes of the extracted 14-vertex certificate archive."""

from hashlib import sha256
from pathlib import Path, PurePosixPath


def digest_file(path):
    h = sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024*1024),b""):
            h.update(block)
    return h.hexdigest()


def main():
    root = Path(__file__).resolve().parent
    listing = (root/"SHA256SUMS").read_text(encoding="utf8").splitlines()
    seen = set()
    for line in listing:
        checksum,name = line.split("  ",1)
        where = PurePosixPath(name)
        if where.is_absolute() or ".." in where.parts or name in seen:
            raise ValueError(f"Invalid manifest path {name!r}")
        seen.add(name)
        if digest_file(root.joinpath(*where.parts)) != checksum:
            raise ValueError(f"SHA-256 mismatch for {name}")
    print(f"Verified SHA-256 for {len(seen)} archived files")


if __name__=="__main__":
    main()
