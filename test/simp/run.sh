#!/bin/bash
# Usage: run.sh HOL_LIGHT_DIR [SEED N]
# Compare rewriting, simplification, inductive definitions and all theorems up to trivia.ml
# with a built upstream HOL Light.  See README.md.
set -euo pipefail
if [ $# -ne 1 ] && [ $# -ne 3 ]; then sed -n 2,4p "$0"; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
tactics=$here/../tactics
src=$(cd "$1" && pwd)
[ -x "$src/ocaml-hol" ] || { echo "$src/ocaml-hol not found: run make there"; exit 2; }
tmp=$(mktemp -d)
[ -n "${KEEP:-}" ] || trap 'rm -rf "$tmp"' EXIT
# the statements of all theorems that are toplevel values
(cd "$src" && sed -nE "s/^let ([A-Za-z_]\w*) *= *((prove|new_definition|new_axiom|new_type_definition|ITAUT|TAUT|GSYM)\b.*)?$/str|stmt \1/p" \
  theorems.ml class.ml trivia.ml | grep -v 'DESTRUCT_TAC\|TAUT$\|_CONV\|_RULE$\|CCONTR$\|REFUTE_THEN\|satisfy\|_EQ_CLAUSE$\|COND_CONG' | sort -u) > "$tmp/cases.txt"
echo "$(wc -l < "$tmp/cases.txt") theorems"
cat "$here/cases.txt" >> "$tmp/cases.txt"
[ $# -eq 1 ] || python3 "$here/randcases.py" "$2" "$3" >> "$tmp/cases.txt"
cat "$tactics/prelude.ml" "$here/prelude.ml" > "$tmp/prelude.ml"
# random cases may loop: these are removed after the run of upstream
cat >> "$tmp/prelude.ml" <<'END'
#load "unix.cma";;
exception Loop;;
Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Loop));;
let case n f = case n (fun () ->
  ignore (Unix.alarm 2);
  let r = try f() with Loop | Stack_overflow -> "loop" | e -> ignore (Unix.alarm 0); raise e in
  ignore (Unix.alarm 0); r);;
END
(sed 's/^import HOL.Proof.Tactics/import HOL.Proof.Trivia/; s/loadBool/loadTrivia/' "$tactics/Prelude.lean"
 cat "$here/Prelude.lean") > "$tmp/Prelude.lean"
python3 "$tactics/gen.py" "$tmp/cases.txt" "$tmp/cases.ml" "$tmp/Cases.lean" "$tmp/Prelude.lean"
# HOL Light up to trivia.ml
sed '/^if use_module/,$d' "$src/hol.ml" > "$tmp/main.ml"
sed '/^loads "trivia.ml"/q' "$src/hol_lib.ml" >> "$tmp/main.ml"
printf '#use "%s/prelude.ml";;\n#use "%s/cases.ml";;\nclose_out out;;\n' "$tmp" "$tmp" >> "$tmp/main.ml"
(cd "$src" && HOLLIGHT_DIR=$src ORC_OUT=$tmp/ml.txt ./ocaml-hol -I "$src" "$tmp/main.ml") > "$tmp/log" 2>&1 ||
  { tail -20 "$tmp/log"; exit 1; }
n=$(wc -l < "$tmp/ml.txt"); m=$(grep -vc '^#\|^$' "$tmp/cases.txt")
[ "$n" = "$m" ] || { KEEP=1; echo "upstream ran only $n of $m cases"; tail -20 "$tmp/log"; exit 1; }
if grep -q 'ok: loop$' "$tmp/ml.txt"; then
  echo "$(grep -c 'ok: loop$' "$tmp/ml.txt") cases loop upstream and are left out"
  grep -v '^#\|^$' "$tmp/cases.txt" | paste -d '\n' - "$tmp/ml.txt" |
    sed -n 'N; /\n[0-9]*\tok: loop$/!{s/\n.*//; p}' > "$tmp/kept.txt"
  mv "$tmp/kept.txt" "$tmp/cases.txt"
  grep -v 'ok: loop$' "$tmp/ml.txt" | cut -f2- | awk '{print NR-1 "\t" $0}' > "$tmp/ml2.txt"
  mv "$tmp/ml2.txt" "$tmp/ml.txt"
  python3 "$tactics/gen.py" "$tmp/cases.txt" "$tmp/cases.ml" "$tmp/Cases.lean" "$tmp/Prelude.lean"
fi
cd "$here/../.."
lake build HOL.Proof.Trivia > /dev/null
lake env lean --run "$tmp/Cases.lean" > "$tmp/lean.out" ||
  { grep -A5 error "$tmp/lean.out" | head -40; exit 1; }
grep -P '^\d+\t' "$tmp/lean.out" > "$tmp/lean.txt" # without warnings
# numbers of invented type variables are not compared
for f in ml lean; do sed -i 's/?[0-9][0-9]*/?N/g' "$tmp/$f.txt"; done
if diff "$tmp/ml.txt" "$tmp/lean.txt"; then
  echo "$(wc -l < "$tmp/ml.txt") cases, no differences; $(grep -c 'ok: ' "$tmp/ml.txt") without failure"
else exit 1; fi
