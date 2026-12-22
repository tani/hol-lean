#!/bin/bash
# Usage: run.sh HOL_LIGHT_DIR [N [SEED]]
# Compare cart.ml and define.ml with a built upstream HOL Light: all theorems, the hand written cases, all
# recursive definitions in its sources, and N random cases of each kind (default 60).  See README.md.
set -euo pipefail
if [ $# -lt 1 ]; then sed -n 2,4p "$0"; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
tactics=$here/../tactics
src=$(cd "$1" && pwd)
[ -x "$src/ocaml-hol" ] || { echo "$src/ocaml-hol not found: run make there"; exit 2; }
tmp=$(mktemp -d)
[ -n "${KEEP:-}" ] || trap 'rm -rf "$tmp"' EXIT
cp "$here/cases.txt" "$tmp/cases.txt"
python3 "$here/gencases.py" "$src" "${3:-1}" "${2:-60}" >> "$tmp/cases.txt"
echo "$(grep -c '^str|stmt [A-Za-z_]' "$tmp/cases.txt") theorems"
(cat "$tactics/prelude.ml" "$here/../simp/prelude.ml"
 sed '/^(\* SAT_RULE as/,/^let sat tm/d; /^let seq/,$d' "$here/../smt/prelude.ml"
 cat "$here/../lists/prelude.ml" "$here/../int/prelude.ml" "$here/../sets/prelude.ml" "$here/prelude.ml") > "$tmp/prelude.ml"
(sed 's/^import HOL.Proof.Tactics/import HOL.Proof.Define/; /^open HOL.Drule/d; /^\/-- Escape like/,$d' \
  "$tactics/Prelude.lean"
 cat "$here/../simp/Prelude.lean"
 sed '/^def seq/,$d' "$here/../smt/Prelude.lean"
 cat "$here/../lists/Prelude.lean" "$here/../int/Prelude.lean" "$here/../sets/Prelude.lean" "$here/Prelude.lean"
 sed 's/loadBool.exec/loadDefine.exec/; 1,/^\/-- Escape like/{/^\/-- Escape like/!d}' "$tactics/Prelude.lean") > "$tmp/Prelude.lean"
python3 "$tactics/gen.py" "$tmp/cases.txt" "$tmp/cases.ml" "$tmp/Cases.lean" "$tmp/Prelude.lean"
# HOL Light up to define.ml
sed '/^if use_module/,$d' "$src/hol.ml" > "$tmp/main.ml"
sed '/^loads "define.ml"/q' "$src/hol_lib.ml" >> "$tmp/main.ml"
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
lake build HOL.Proof.Define:dynlib > /dev/null
# the compiled code of the modules
plugins=$(python3 -c 'import json, sys
print(" ".join("--plugin=" + p["path"] for p in json.load(open(sys.argv[1]))["plugins"]))' \
  .lake/build/ir/HOL/Proof/Define.setup.json)
lake env lean $plugins --plugin=.lake/build/lib/lean/HOLLight4_HOL_Proof_Define.so \
  --run "$tmp/Cases.lean" > "$tmp/lean.out" ||
  { grep -A5 error "$tmp/lean.out" | head -40; exit 1; }
grep -P '^\d+\t' "$tmp/lean.out" > "$tmp/lean.txt" # without warnings
# numbers of invented type variables are not compared
# and of a type error only that there is one: some terms of the libraries have types only there
for f in ml lean; do
  sed -i 's/?[0-9][0-9]*/?N/g; s/\(typechecking error (initial type assignment)\).*/\1/' "$tmp/$f.txt"
done
if diff "$tmp/ml.txt" "$tmp/lean.txt"; then
  echo "$(wc -l < "$tmp/ml.txt") cases, no differences; $(grep -c 'ok: ' "$tmp/ml.txt") without failure," \
    "$(wc -l < "$tmp/timeouts") given up"
else exit 1; fi
