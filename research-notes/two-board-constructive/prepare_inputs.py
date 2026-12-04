"""Retrieve the three public inputs, check their digests and rebuild the sampler table."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from urllib.request import Request, urlopen


HERE = Path(__file__).resolve().parent


def charge_table(certificate):
    scale = int(Fraction(certificate["L"]) * certificate["coordinate_denominator"])
    points = []
    for x, y, weight in certificate["point_orbits"]:
        orbit = sorted({(a, b) for u, v in [(x, y), (y, x)]
                        for a in [u, scale - u] for b in [v, scale - v]})
        points.extend(f"{a} {b} {weight}" for a, b in orbit)
    features = []
    for orbit in certificate["threshold_orbits"]:
        for sites in orbit["sets"]:
            truth = []
            for mask in range(1 << len(sites)):
                if "winning_masks" in orbit:
                    active = any((mask & w) == w for w in orbit["winning_masks"])
                else:
                    weights = orbit.get("coefficients", [1] * len(sites))
                    active = sum(w for j, w in enumerate(weights) if mask & (1 << j)) >= orbit["threshold"]
                truth.append("1" if active else "0")
            features.append(" ".join(map(str, [len(sites), orbit["weight"], *sites, "".join(truth)])))
    return ("\r\n".join([f"{len(points)} {len(features)}", *points, *features]) + "\r\n").encode("ascii")


def main():
    manifest = json.loads((HERE / "external-inputs.json").read_bytes())
    for name, record in manifest.items():
        destination = HERE / name
        if destination.exists():
            data = destination.read_bytes()
        else:
            request = Request(record["url"], headers={"User-Agent": "geometry-research-notes"})
            with urlopen(request, timeout=30) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != record["sha256"]:
            raise ValueError(f"Unexpected input digest for {name}")
        if not destination.exists():
            destination.write_bytes(data)
    table = charge_table(json.loads((HERE / "R071-certificate.json").read_bytes()))
    if hashlib.sha256(table).hexdigest() != "a26a82774c7177f44bb24c798c553d10f44485be0a8ca23f9683da66c63e327a":
        raise ValueError("Unexpected reconstructed charge table digest")
    (HERE / "charge.dat").write_bytes(table)


if __name__ == "__main__":
    main()
