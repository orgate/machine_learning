#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; assert sys.version_info >= (3,10) and __debug__'
case "${1:-all}" in
  all|--python) python3 regression.py; python3 extra.py; python3 completed.py; python3 FlagshipII_Matrix4.py; python3 FlagshipII_Extended_Checks.py ;;
  --lean-only) ;;
  *) echo 'Expected --python, --lean-only or no arguments'; exit 2 ;;
esac
if [ "${1:-}" = "--python" ]; then exit 0; fi
lean --version
lean --version | grep -F 'version 4.19.0,' >/dev/null
lake --version
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
for module in Kernel Bridge Tensor Cover Graph Fibres Factor Blocks Moments; do
  echo "Elaborating $module"
  lean -s 65536 -o "$tmp/$module.olean" "$module.lean"
done
python3 paper_check.py audit Moments $(sed 's/^/FlagshipII./' declarations.txt) > "$tmp/Audit.lean"
lean -s 65536 "$tmp/Audit.lean" | tee "$tmp/check.log"
python3 - "$tmp/check.log" <<'PY'
import re,sys
src='\n'.join(p.read_text() for p in __import__('pathlib').Path('.').glob('*.lean'))
if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|sorryAx)\b',src): sys.exit('Source requires review')
names=open('declarations.txt').read().split()
assert len(names)==len(set(names)) and sorted(names)==sorted(re.findall(r'^theorem (\w+)',src,re.M))
wanted={'FlagshipII.'+n for n in names}
seen=set()
for l in open(sys.argv[1]):
    m=re.match(r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])$",l.strip())
    if not m: continue
    assert m[1] not in seen
    seen.add(m[1])
    if m[3]: assert set(m[3].split(', ')) <= {'propext','Classical.choice','Quot.sound'}, l
assert seen==wanted,(wanted-seen,seen-wanted)
print('Strict import audit passed:',len(seen),'distinct theorems')
PY
