"""Read-only ZIP preflight and Lean audit generator. Python 3.10+."""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import unicodedata
from zipfile import ZipFile, BadZipFile

def safe(name):
    if (not name or "\\" in name or ":" in name or
        any(ord(c)<32 for c in name) or
        any(s in {"", ".", ".."} for s in name.split("/"))):
        raise ValueError(f"unsafe or ambiguous path {name!r}")
    return PurePosixPath(name)

def digest(stream):
    h = hashlib.sha256()
    for data in iter(lambda: stream.read(1024*1024), b""):
        h.update(data)
    return h.hexdigest()

def archive(path):
    with path.open("rb") as stream:
        print("SHA256", digest(stream), path.name)
    hashes, seen, manifests = {}, set(), {}
    with ZipFile(path) as z:
        if sum(i.file_size for i in z.infolist()) > 2**30:
            raise ValueError("Local inspection limit of 1 GiB exceeded")
        for i in z.infolist():
            p = safe(i.filename.removesuffix("/"))
            key = unicodedata.normalize("NFC", str(p)).casefold()
            if key in seen or stat.S_ISLNK(i.external_attr >> 16):
                raise ValueError(f"duplicate, name collision or symlink {p}")
            seen.add(key)
            if i.is_dir():
                continue
            if set(p.parts) & {".git",".lake","__pycache__",".env",".DS_Store","__MACOSX"} or p.suffix in {".olean",".pem",".key",".aux",".pyc"}:
                print("REVIEW unexpected file",p)
            with z.open(i) as stream:
                hashes[p] = digest(stream)
            if p.name == "SHA256SUMS":
                if i.file_size > 8*1024*1024:
                    raise ValueError("oversized manifest")
                manifests[p] = z.read(i).decode("utf-8-sig").splitlines()
        for p in hashes:
            if any(q in hashes for q in p.parents):
                raise ValueError(f"file also used as directory {p}")
        print("Files",len(hashes),"Lean",sum(p.suffix==".lean" for p in hashes))
        tex = [str(p) for p in hashes if p.suffix==".tex" and len(p.parts)==1]
        print("Top-level TeX",tex or "none, check source layout")
        if not manifests:
            print("REVIEW no SHA256SUMS found")
        for m, lines in manifests.items():
            checked = set()
            for line in lines:
                if not line.strip():
                    continue
                match = re.fullmatch(r"([a-fA-F0-9]{64}) [ *](.+)",line)
                if not match:
                    raise ValueError(f"invalid line in {m}")
                p = m.parent / safe(match[2].removeprefix("./"))
                if p in checked or hashes.get(p)!=match[1].lower():
                    raise ValueError(f"duplicate, missing or changed file {p}")
                checked.add(p)
            if not checked:
                raise ValueError(f"empty manifest {m}")
            print(m,len(checked),"checks passed")
            for p in hashes:
                if m.parent in p.parents and p!=m and p not in checked:
                    print("REVIEW unlisted file",p)
        print("ZIP read complete. Check provenance and any REVIEW lines separately.")

def audit(module, names):
    # Reject unsupported syntax instead of interpolating arbitrary Lean commands.
    for token in [module,*names]:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*",token):
            raise ValueError(f"use simple qualified Lean identifiers or audit manually: {token!r}")
    print("import",module)
    for item in dict.fromkeys(names):
        print("#check",item)
        print("#print axioms",item)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    commands=parser.add_subparsers(dest="command",required=True)
    commands.add_parser("archive").add_argument("path",type=Path)
    a=commands.add_parser("audit")
    a.add_argument("module")
    a.add_argument("names",nargs="+")
    args=parser.parse_args()
    try:
        if args.command=="archive":
            archive(args.path)
        else:
            audit(args.module,args.names)
    except (ValueError, OSError, RuntimeError, BadZipFile) as error:
        sys.exit(f"FAILED {error}")
