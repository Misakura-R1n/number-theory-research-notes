"""Download the two published data files used by the smooth-neighbour tests."""
import hashlib
from pathlib import Path
from urllib.request import Request, urlopen


sources = (
    ("all200twins.txt", "https://zenodo.org/api/records/18234089/files/all200twins.txt/content",
     "fbc0a9ce238fa417834f6c7cae104864271a534e0928f49ad821799986f1808f"),
    ("evensort.tmp", "https://web.math.pmf.unizg.hr/~fnajman/evensort.txt",
     "05dd3086ca24abf63f4ae1fa2f20957db6a32a5a5e3d341e6c495aeba637d5fc"),
)


def main():
    root = Path(__file__).resolve().parent
    for name, url, expected in sources:
        target = root / name
        if target.is_file() and hashlib.sha256(target.read_bytes()).hexdigest() == expected:
            print(name, expected)
            continue
        with urlopen(Request(url, headers={"User-Agent": "number-theory-research-notes/1"}), timeout=120) as reply:
            data = reply.read()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"Unexpected SHA-256 for {name}")
        target.write_bytes(data)
        print(name, expected)


if __name__ == "__main__":
    main()
