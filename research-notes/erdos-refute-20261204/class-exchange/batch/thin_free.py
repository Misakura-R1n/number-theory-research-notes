"""Delete newly added odd-side classes which are redundant after the old tail is restored."""
from probe import *
import random
def thin(source,tag,priority):
    source=Path(source);a=read(source);orig=read(EX/'thin-001.txt')
    u=Universe(list(a.items()));active=set(a)
    rest=[d for d in a if d not in orig and d not in priority]
    random.Random(273).shuffle(rest)
    for d in list(priority)+rest:
        if d not in active:continue
        signs=[v if m in active and m!=d else -v for m,v in u.controls.items()]
        if not u.s.solve(assumptions=signs+u.digits(d,a[d])):active.remove(d)
    keep={d:r for d,r in a.items() if d in active}
    u.close();v=Universe(list(keep.items()));v.close()
    (HERE/f'{tag}-half.txt').write_text(''.join(f'{d} {r}\n' for d,r in sorted(keep.items())),encoding='ascii')
    print(len(a),len(keep),'freed requested',[d for d in priority if d in a and d not in keep],flush=True)
if __name__=='__main__':thin(sys.argv[1],sys.argv[2],list(map(int,sys.argv[3:])))
