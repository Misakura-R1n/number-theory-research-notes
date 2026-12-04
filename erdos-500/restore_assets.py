from argparse import ArgumentParser
import hashlib
import json
from pathlib import Path, PurePosixPath
from shutil import copyfileobj
from tempfile import NamedTemporaryFile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent


def checksum(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def local_path(name):
    relative = PurePosixPath(name)
    if relative.is_absolute() or '..' in relative.parts or ':' in name or '\\' in name:
        raise ValueError(f'Unexpected path in asset: {name}')
    path = ROOT.joinpath(*relative.parts).resolve()
    if not path.is_relative_to(ROOT):
        raise ValueError(f'Path escapes project: {name}')
    return path


def install(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=destination.parent, delete=False) as temp:
        draft = Path(temp.name)
        try:
            copyfileobj(source, temp)
        except BaseException:
            temp.close()
            draft.unlink(missing_ok=True)
            raise
    try:
        if destination.exists():
            if checksum(destination) != checksum(draft):
                raise FileExistsError(f'Existing file has different contents: {destination}')
        else:
            draft.replace(destination)
    finally:
        draft.unlink(missing_ok=True)


def main():
    parser = ArgumentParser(description='Verify and place downloaded Erdős 500 release assets.')
    parser.add_argument('downloads', type=Path)
    parser.add_argument('names', nargs='*', help='Optional individual asset names')
    parser.add_argument('--check-only', action='store_true')
    args = parser.parse_args()
    assets = json.loads((ROOT / 'assets.json').read_text(encoding='utf8'))
    known = {asset['file'] for asset in assets}
    unknown = set(args.names) - known
    if unknown:
        parser.error(f'Unknown asset name(s): {sorted(unknown)}')
    for asset in assets:
        name = asset['file']
        if args.names and name not in args.names:
            continue
        file = args.downloads / name
        if file.stat().st_size != asset['bytes'] or checksum(file) != asset['sha256']:
            raise ValueError(f'Size or SHA-256 mismatch for {name}')
        if not args.check_only:
            if asset['mode'] == 'copy':
                with file.open('rb') as source:
                    install(source, local_path(asset['install']))
            else:
                with ZipFile(file) as archive:
                    for info in archive.infolist():
                        if not info.is_dir():
                            with archive.open(info) as source:
                                install(source, local_path(info.filename))
        print(name, 'OK')


if __name__ == '__main__':
    main()
