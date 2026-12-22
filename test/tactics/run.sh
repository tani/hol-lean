#!/bin/bash
# Usage: run.sh HOL_LIGHT_DIR [SEED N]
# Compare rules, conversions and tactics with a built upstream HOL Light.  See README.md.
set -euo pipefail
if [ $# -ne 1 ] && [ $# -ne 3 ]; then sed -n 2,3p "$0"; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
[ -x "$src/ocaml-hol" ] || { echo "$src/ocaml-hol not found: run make there"; exit 2; }
tmp=$(mktemp -d)
[ -n "${KEEP:-}" ] || trap 'rm -rf "$tmp"' EXIT
cp "$here/cases.txt" "$tmp/cases.txt"
[ $# -eq 1 ] || python3 "$here/randcases.py" "$2" "$3" >> "$tmp/cases.txt"
python3 "$here/gen.py" "$tmp/cases.txt" "$tmp/cases.ml" "$tmp/Cases.lean" "$here/Prelude.lean"
# HOL Light up to tactics.ml
sed '/^if use_module/,$d' "$src/hol.ml" > "$tmp/main.ml"
sed '/^loads "tactics.ml"/q' "$src/hol_lib.ml" >> "$tmp/main.ml"
printf '#use "%s/prelude.ml";;\n#use "%s/cases.ml";;\nclose_out out;;\n' "$here" "$tmp" >> "$tmp/main.ml"
(cd "$src" && HOLLIGHT_DIR=$src ORC_OUT=$tmp/ml.txt ./ocaml-hol -I "$src" "$tmp/main.ml") > "$tmp/log" 2>&1 ||
  { tail -20 "$tmp/log"; exit 1; }
cd "$here/../.."
lake build HOL.Proof.Tactics > /dev/null
lake env lean --run "$tmp/Cases.lean" > "$tmp/lean.out" ||
  { grep -A5 error "$tmp/lean.out" | head -40; exit 1; }
grep -P '^\d+\t' "$tmp/lean.out" > "$tmp/lean.txt" # without warnings
# numbers of invented type variables are not compared
for f in ml lean; do sed -i 's/?[0-9][0-9]*/?N/g' "$tmp/$f.txt"; done
n=$(wc -l < "$tmp/ml.txt"); m=$(grep -vc '^#\|^$' "$tmp/cases.txt")
[ "$n" = "$m" ] || { KEEP=1; echo "upstream ran only $n of $m cases"; tail -20 "$tmp/log"; exit 1; }
if diff "$tmp/ml.txt" "$tmp/lean.txt"; then echo "$n cases, no differences"; else exit 1; fi
