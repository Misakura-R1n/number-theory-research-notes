"""Index the stated premises of publicly checked implications for offline review."""
import sys
import collections
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = Path(sys.argv[1])
tasks = json.loads((HERE / 'task-wordings.json').read_text(encoding='utf8'))['tasks']
by_wording = collections.defaultdict(list)
for task in tasks:
    by_wording[task['plain_statement']['en'].strip()].append(task['id'])


def arguments(source, name):
    match = re.search(r'\b(?:theorem|lemma)\s+(?:[\w.]*\.)?' + name + r'\b', source)
    if not match:
        return []
    rest = re.sub(r'--[^\n]*', '', source[match.end():]).lstrip()
    result = []
    while rest.startswith('('):
        depth = 1
        for j in range(1, len(rest)):
            char = rest[j]
            depth += (char == '(') - (char == ')')
            if depth == 0:
                break
        else:
            return []
        result.append(rest[1:j].partition(':')[2].strip())
        rest = rest[j+1:].lstrip()
    return result


data = []
for file in (REPO / 'lean/Conjectures/Cuts').glob('Cut*.lean'):
    src = file.read_text(encoding='utf8')
    premises = arguments(src, file.stem)
    for comment in re.finditer(r'(?im)^\s*--\s*child\s+(\d+)\s+en\s*:\s*(.+)$', src):
        pos = int(comment[1]) - 1
        wording = comment[2].strip()
        ids = by_wording.get(wording)
        if ids and 0 <= pos < len(premises):
            data.append(dict(file=file.stem, position=pos+1, ids=ids, premise=premises[pos], wording=wording))

(HERE / 'open-premises.json').write_text(json.dumps(data, ensure_ascii=False), encoding='utf8')
print(len(data), 'local premise and description matches')
