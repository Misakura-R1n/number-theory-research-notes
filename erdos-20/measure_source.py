"""Count the union of source lines for an inventory from ProofDependencies.lean."""

import argparse
import json
from collections import defaultdict
from pathlib import Path


def measure(inventory, roots):
    files = defaultdict(list)
    unmapped = []
    for line in inventory.read_text(encoding='utf-8').splitlines():
        row = json.loads(line)
        if row['start'] is None or row['end'] is None:
            unmapped.append(row['name'])
            continue
        files[row['module']].append((row['start'], row['end']))

    missing = []
    sizes = {}
    for module, spans in files.items():
        rel = Path(*module.split('.')).with_suffix('.lean')
        src = next((root / rel for root in roots if (root / rel).is_file()), None)
        if src is None:
            missing.append(module)
            continue
        lines = src.read_bytes().splitlines()
        last = 0
        total = 0
        for left, right in sorted(spans):
            if not 1 <= left <= right <= len(lines):
                raise ValueError(f'{src}: invalid span {left}..{right}')
            # Use LF everywhere so host checkout conventions do not affect results.
            total += sum(len(s) + 1 for s in lines[max(last, left - 1):right])
            last = max(last, right)
        sizes[module] = total
    return {'modules_with_ranges': len(files), 'missing_modules': missing,
            'constants_without_ranges': unmapped, 'bytes_on_mapped_lines': sum(sizes.values()),
            'bytes_per_module': dict(sorted(sizes.items(), key=lambda item: -item[1]))}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inventory', type=Path)
    parser.add_argument('source_roots', type=Path, nargs='+')
    args = parser.parse_args()
    print(json.dumps(measure(args.inventory, args.source_roots), indent=2))
