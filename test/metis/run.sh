#!/bin/bash
# Usage: run.sh HOL_LIGHT_DIR [N [SEED]]
# Compare Metis with a built upstream HOL Light, on the hand written cases and on N random
# ones (default 300).  See README.md.
set -euo pipefail
if [ $# -lt 1 ]; then sed -n 2,4p "$0"; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
tactics=$here/../tactics
src=$(cd "$1" && pwd)
[ -x "$src/ocaml-hol" ] || { echo "$src/ocaml-hol not found: run make there"; exit 2; }
tmp=$(mktemp -d)
[ -n "${KEEP:-}" ] || trap 'rm -rf "$tmp"' EXIT
cp "${CASES:-$here/cases.txt}" "$tmp/cases.txt"
python3 "$here/randcases.py" "${2:-300}" "${3:-1}" >> "$tmp/cases.txt"
cat "$tactics/prelude.ml" "$here/prelude.ml" > "$tmp/prelude.ml"
(sed 's/^import HOL.Proof.Tactics/import HOL.Proof.Arith/; s/loadBool/loadArith/; /^open HOL.Drule/d' \
  "$tactics/Prelude.lean"
 cat "$here/Prelude.lean") > "$tmp/Prelude.lean"
python3 "$tactics/gen.py" "$tmp/cases.txt" "$tmp/cases.ml" "$tmp/Cases.lean" "$tmp/Prelude.lean"
sed -i 's/^def _root_.main : IO Unit := runCases/def _root_.main : IO Unit := runMetis/' "$tmp/Cases.lean"
# HOL Light up to arith.ml
sed '/^if use_module/,$d' "$src/hol.ml" > "$tmp/main.ml"
sed '/^loads "arith.ml"/q' "$src/hol_lib.ml" >> "$tmp/main.ml"
printf 'verbose := false;;\n#use "%s/prelude.ml";;\n#use "%s/cases.ml";;\nclose_out out;;\n' "$tmp" "$tmp" >> "$tmp/main.ml"
(cd "$src" && HOLLIGHT_DIR=$src ORC_OUT=$tmp/ml.txt TIME_LIMIT=${TIME_LIMIT:-1} ./ocaml-hol -I "$src" "$tmp/main.ml") \
  > "$tmp/log" 2> "$tmp/ml.time" || { tail -20 "$tmp/log"; exit 1; }
n=$(wc -l < "$tmp/ml.txt"); m=$(grep -vc '^#\|^$' "$tmp/cases.txt")
[ "$n" = "$m" ] || { KEEP=1; echo "upstream ran only $n of $m cases"; tail -20 "$tmp/log"; exit 1; }
# Cases that took too long upstream are not run in Lean.
grep -P '\ttimeout \[' "$tmp/ml.txt" | tr -d '[]' > "$tmp/timeouts" || true
sed -i 's/\ttimeout \[/\terror: timeout [/' "$tmp/ml.txt"
awk '{print "s/^def case" $1 " : .*/def case" $1 " : HolM String := tooLong " $3 " " $4 "/"}' "$tmp/timeouts" > "$tmp/skip.sed"
sed -i -f "$tmp/skip.sed" "$tmp/Cases.lean"
cd "$here/../.."
lake build HOL.Proof.Arith > /dev/null
# with the compiled library, which is about seven times as fast as the interpreter
lake setup-file "$tmp/Cases.lean" > "$tmp/setup.json" 2> /dev/null
lake env lean --setup "$tmp/setup.json" --run "$tmp/Cases.lean" > "$tmp/lean.out" 2> "$tmp/lean.time" ||
  { grep -A5 error "$tmp/lean.out" | head -40; exit 1; }
grep -P '^\d+\t' "$tmp/lean.out" > "$tmp/lean.txt" # without warnings
# numbers of invented type variables are not compared
for f in ml lean; do sed -i 's/?[0-9][0-9]*/?N/g' "$tmp/$f.txt"; done
if diff "$tmp/ml.txt" "$tmp/lean.txt"; then
  echo "$(wc -l < "$tmp/ml.txt") cases, no differences; $(grep -c 'ok: ' "$tmp/ml.txt") without failure," \
    "$(wc -l < "$tmp/timeouts") given up"
else exit 1; fi
