"""Replay the stored finite-field empty-row extrema for four translated parabolas."""
from pathlib import Path


def range_of_empty_rows(p):
    squares = {x * x % p for x in range(p)}
    nonsquare = next(x for x in range(1, p) if x not in squares)
    images = []
    for multiplier in (1, nonsquare):
        values = {multiplier * x % p for x in squares}
        translated = [sum(1 << ((a + h) % p) for a in values) for h in range(p)]
        images.append(translated)
    minimum, maximum = p, 0
    for u in range(2, p):
        for v in range(u + 1, p):
            for shifts in images:
                empty = p - (shifts[0] | shifts[1] | shifts[u] | shifts[v]).bit_count()
                minimum = min(minimum, empty)
                maximum = max(maximum, empty)
    return minimum, maximum


if __name__ == "__main__":
    data = Path(__file__).with_name("four-parabola-row-check.txt")
    rows = [tuple(map(int, line.split())) for line in data.read_text().splitlines()]
    for p, minimum, maximum in rows:
        assert range_of_empty_rows(p) == (minimum, maximum), p
    print(f"Verified {len(rows)} prime-field row-count ranges")
