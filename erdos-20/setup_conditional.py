"""Prepare an independent 4.36 port with an explicit spectral-price hypothesis.

Upstream: openai/math 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
"""

from pathlib import Path
import json
import re
import shutil
import sys


original, output, official = map(Path, sys.argv[1:])
output.mkdir(parents=True, exist_ok=False)
s = 'OAI.Combinatorics.Sunflower.'
pending = [s + 'FixedBase']
visited = set()
while pending:
    module = pending.pop()
    if module in visited:
        continue
    visited.add(module)
    relative = Path(*module.split('.')).with_suffix('.lean')
    text = (original / relative).read_text(encoding='utf-8')
    if module == s + 'RuleDevices':
        text = text.replace(s + 'Placement.Rules', s + 'Placement.RuleSites')
        source = (original / 'OAI/Combinatorics/Sunflower/Placement/Rules.lean').read_text(encoding='utf-8')
        start = source.index('theorem exists_priced_placement (n : ℕ) :')
        signature = source[start:source.index(' := by', start)]
        hypothesis = signature.replace('theorem exists_priced_placement (n : ℕ) :',
                                       'def HasPricedPlacements : Prop := ∀ n : ℕ,')
        text = text.replace('/-- One spectral point', hypothesis + '\n\n/-- One spectral point')
        text = text.replace('theorem exists_devices (n : ℕ)', 'theorem exists_devices (prices : HasPricedPlacements) (n : ℕ)')
        text = text.replace(':= exists_priced_placement n', ':= prices n')
    if module == s + 'FixedBase':
        text = text.replace('theorem fixedBase_words (r', 'theorem fixedBase_words (prices : RuleDevices.HasPricedPlacements) (r')
        text = text.replace('RuleDevices.exists_devices n', 'RuleDevices.exists_devices prices n')
        text = text.replace('theorem erdosRadoSunflower (r', 'theorem erdosRadoSunflower (prices : RuleDevices.HasPricedPlacements) (r')
        text = text.replace(':= fixedBase_words r hr', ':= fixedBase_words prices r hr')
    dest = output / relative
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(text, encoding='utf-8', newline='\n')
    pending.extend(re.findall(r'^(?:public )?import (OAI\.[\w.]+)', text, re.M))

transfer = (Path(__file__).parent / 'P20TransferFour' / 'TestTransfer.lean').read_text(encoding='utf-8')
tail = transfer[transfer.index('theorem erdosTwentyFrozenOfSunflower'):]
tail = tail.replace('theorem testFrozenOfWords (fixedBase_words : HoldsFixedBaseWords)',
                    'theorem frozenOfPricedPlacements (prices : RuleDevices.HasPricedPlacements)')
tail = tail.replace('erdosRadoSunflower.{0} fixedBase_words r hr', 'erdosRadoSunflower.{0} prices r hr')
target = output / 'Frozen.lean'
target.write_text('import OAI.Combinatorics.Sunflower.FixedBase\nimport Mathlib\n' +
                  'open OAI.Combinatorics.Sunflower\n\nopen scoped Classical in\n' + tail, encoding='utf-8')

shutil.copyfile(official / 'lean-toolchain', output / 'lean-toolchain')
manifest = json.loads((official / 'lake-manifest.json').read_bytes())
manifest['name'] = 'SunflowerConditional'
(output / 'lake-manifest.json').write_text(json.dumps(manifest, ensure_ascii=False), encoding='utf-8')
(output / 'lakefile.toml').write_text('name = "SunflowerConditional"\n\n' +
    '[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4"\n' +
    'rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"\n\n[[lean_lib]]\nname = "OAI"\n\n' +
    '[[lean_lib]]\nname = "Frozen"\n', encoding='utf-8')
(output / '.lake').mkdir(exist_ok=True)
print(f'{len(visited)} source modules in {output}')
