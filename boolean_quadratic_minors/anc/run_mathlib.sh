#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; assert sys.version_info >= (3,10) and __debug__'
expected=c44e0c8ee63ca166450922a373c7409c5d26b00b
if [ "$#" -eq 1 ]; then
  anchor="$(cd "$1" && pwd -P)"
  head="$(git -C "$anchor/.lake/packages/mathlib" rev-parse HEAD)"
  echo "Mathlib $head"
  [ "$head" = "$expected" ] || { echo "Expected Mathlib $expected"; exit 1; }
  deps="$(cd "$anchor" && lake env printenv LEAN_PATH)"
  export LEAN_PATH="$(python3 -c 'import os,sys; print(os.pathsep.join(os.path.abspath(os.path.join(sys.argv[1], p)) for p in sys.argv[2].split(os.pathsep) if p))' "$anchor" "$deps")"
elif [ "$#" -eq 0 ] && [ -n "${MATHLIB_LEAN_PATH:-}" ]; then
  export LEAN_PATH="$MATHLIB_LEAN_PATH"
  echo "Using supplied binary dependencies. Verify Mathlib source separately at $expected"
else
  echo "Pass the absolute directory of a built Lake project using Mathlib $expected" >&2
  exit 2
fi
lean --version
lean --version | grep -F 'version 4.19.0,' >/dev/null
lake --version
python3 check_mathlib.py
