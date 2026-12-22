#!/bin/bash
# Usage: run.sh HOL_LIGHT_DIR [N [SEED]]
# Compare wf.ml, calc_num.ml, normalizer.ml and grobner.ml with a built upstream HOL Light: all
# theorems, the hand written cases and N random calculations (default 600).  See README.md.
set -euo pipefail
if [ $# -lt 1 ]; then sed -n 2,4p "$0"; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
tactics=$here/../tactics
src=$(cd "$1" && pwd)
[ -x "$src/ocaml-hol" ] || { echo "$src/ocaml-hol not found: run make there"; exit 2; }
tmp=$(mktemp -d)
[ -n "${KEEP:-}" ] || trap 'rm -rf "$tmp"' EXIT
python3 "$here/gencases.py" "$src" "${3:-1}" "${2:-600}" > "$tmp/cases.txt"
echo "$(grep -c '^str|stmt' "$tmp/cases.txt") theorems"
cat "$here/cases.txt" >> "$tmp/cases.txt"
cat "$tactics/prelude.ml" "$here/../simp/prelude.ml" "$here/prelude.ml" > "$tmp/prelude.ml"
(sed 's/^import HOL.Proof.Tactics/import HOL.Proof.Grobner/; /^open HOL.Drule/d; /^\/-- Escape like/,$d' \
  "$tactics/Prelude.lean"
 cat "$here/../simp/Prelude.lean" "$here/Prelude.lean"
 sed 's/loadBool.exec/((loadGrobner *> bool_defs).exec)/; 1,/^\/-- Escape like/{/^\/-- Escape like/!d}' "$tactics/Prelude.lean") > "$tmp/Prelude.lean"
python3 "$tactics/gen.py" "$tmp/cases.txt" "$tmp/cases.ml" "$tmp/Cases.lean" "$tmp/Prelude.lean"
# HOL Light up to grobner.ml
sed '/^if use_module/,$d' "$src/hol.ml" > "$tmp/main.ml"
sed '/^loads "grobner.ml"/q' "$src/hol_lib.ml" >> "$tmp/main.ml"
printf 'verbose := false;;\n#use "%s/prelude.ml";;\n#use "%s/cases.ml";;\nclose_out out;;\n' "$tmp" "$tmp" >> "$tmp/main.ml"
(cd "$src" && HOLLIGHT_DIR=$src ORC_OUT=$tmp/ml.txt ./ocaml-hol -I "$src" "$tmp/main.ml") > "$tmp/log" 2>&1 ||
  { tail -20 "$tmp/log"; exit 1; }
n=$(wc -l < "$tmp/ml.txt"); m=$(grep -vc '^#\|^$' "$tmp/cases.txt")
[ "$n" = "$m" ] || { KEEP=1; echo "upstream ran only $n of $m cases"; tail -20 "$tmp/log"; exit 1; }
# Cases that take too long upstream are not run in Lean.
grep -P '\ttimeout$' "$tmp/ml.txt" | cut -f1 > "$tmp/timeouts" || true
sed -i 's/\ttimeout$/\terror: timeout/' "$tmp/ml.txt"
sed "s/.*/\/^def _root_.main\/s\/\\\\bcase&\\\\b\/failwith \"timeout\"\//" "$tmp/timeouts" > "$tmp/skip.sed"
sed -i -f "$tmp/skip.sed" "$tmp/Cases.lean"
cd "$here/../.."
lake build HOL.Proof.Grobner > /dev/null
lake env lean --run "$tmp/Cases.lean" > "$tmp/lean.out" ||
  { grep -A5 error "$tmp/lean.out" | head -40; exit 1; }
grep -P '^\d+\t' "$tmp/lean.out" > "$tmp/lean.txt" # without warnings
# numbers of invented type variables are not compared
for f in ml lean; do sed -i 's/?[0-9][0-9]*/?N/g' "$tmp/$f.txt"; done
if diff "$tmp/ml.txt" "$tmp/lean.txt"; then
  echo "$(wc -l < "$tmp/ml.txt") cases, no differences; $(grep -c 'ok: ' "$tmp/ml.txt") without failure," \
    "$(wc -l < "$tmp/timeouts") given up"
else exit 1; fi
