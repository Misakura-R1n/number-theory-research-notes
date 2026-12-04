"""Create private reproducibility archives with stable project-relative file names."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZIP_DEFLATED
import json,sys
workspace=Path(__file__).resolve().parent.parent
task=workspace/'erdos500-19'

def archive(dest,paths):
    files=sorted(set(p.resolve() for p in paths))
    assert all(p.is_file() and p.is_relative_to(workspace) for p in files)
    interim=dest.with_suffix('.tmp')
    with ZipFile(interim,'w',compression=ZIP_DEFLATED,compresslevel=4) as z:
        for p in files:z.write(p,p.relative_to(workspace).as_posix())
    with ZipFile(interim) as z:assert z.testzip() is None and len(z.namelist())==len(files)
    interim.replace(dest)
    receipt=dict(file=dest.name,bytes=dest.stat().st_size,sha256=sha256(dest.read_bytes()).hexdigest(),files=len(files))
    dest.with_suffix('.manifest.json').write_text(json.dumps(receipt,indent=2))
    print(receipt)

if __name__=='__main__':
    key=sys.argv[1]
    if key=='c13':
        d=task/'direct19';assert (d/'full-c13/complete.json').is_file()
        fixed=['enumerate13.cpp','enumerate13.exe','csp_seed.hpp','seeds17.txt','orbits13.txt','generators.txt',
               'run13.py','replay13.py','finish_c13.py','color_controls.cpp','color-controls.txt','seed_automorphisms.py',
               'orbit_enumerator.cpp','orbit_enumerator.exe','19-two-point-projection.zip','十九点双删链接.md','共度十三核验方法.md','共度十三终核.md']
        opts=[p for p in (d/'full-c13').rglob('*') if p.is_file() and p.suffix in ('.txt','.tsv','.json')]
        archive(d/'complete-core405-c13.zip',[d/s for s in fixed]+opts)
    elif key=='s4':
        d=task/'high16-triangle';assert (d/'summary-four-plus-69-69.json').is_file()
        fixed=['16-core-outside-edge-size3.zip','十六点核外成边.md','s4-orbits.txt','aut16.txt','orbits16.cpp','seed16.hpp','full_pair138.cpp','full_pair138.exe','unknown485.cpp','unknown485.exe','known_positive.py','known-485-projections.json','known-s4-all.txt','known-s4-novel-left.tsv','known-s4-novel.tsv','run_pair138.py','audit_size4.py','summary-four-plus-69-69.json']
        files=[d/f for f in fixed]+[workspace/'erdos500-17/level-16.txt',task/'closure405/round-000-parents-485.txt']
        files.extend(p for fol in d.glob('stage12-*') for p in fol.iterdir() if p.is_file())
        files.extend((d/'pair12-witness').glob('*'));files.extend(d.glob('extra-novel*'))
        archive(d/'complete-color-size-four-69-69.zip',files)
    elif key=='standard':
        d=task/'high16-triangle';fixed=['标准十六点核三色覆盖.md','十六点核外成边.md','16-core-outside-edge-size3.zip','complete_color.py','fixed_color_cover.py','special_color.py','audit_special.py','special_proofs.py','cover_proofs.py','run_special_drats.py','verify_standard.py','standard-summary.json']
        files=[d/f for f in fixed]+[workspace/'erdos500-17/level-16.txt',workspace/'erdos500-14/cert-chain-3-14/drat-trim.c',workspace/'erdos500-14/cert-chain-3-14/drat-trim.exe']
        files.extend(p for p in (d/'color-covers').iterdir() if p.name.startswith(('0-','special-0-','proof-0-','proofs-0.')))
        files.extend((d/'special-drat').glob('0-*'))
        archive(d/'standard-16-outside-edge.zip',files)
    else:raise ValueError(key)
