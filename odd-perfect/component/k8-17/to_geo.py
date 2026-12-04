import json,sys
from pathlib import Path
for f in sys.argv[1:]:
    file=Path(f)
    data=json.loads(file.read_text())
    rows=data['sections']
    with file.with_suffix('.txt').open('w') as out:
        print(data.get('fourth',257),data['q5'],len(rows),file=out)
        for a,b,spans in rows:
            print(a,b,len(spans),*(t for row in spans for t in row),file=out)
