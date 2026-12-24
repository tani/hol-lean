#!/bin/bash
# Usage: run.sh HOL_LIGHT_DIR
# Compare the names bound at toplevel by the core of a built upstream HOL Light with those of the port,
# and with the list of names without a counterpart in counterparts.md.  See README.md.
set -euo pipefail
if [ $# -lt 1 ]; then sed -n 2,4p "$0"; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
[ -x "$src/ocaml-hol" ] || { echo "$src/ocaml-hol not found: run make there"; exit 2; }
tmp=$(mktemp -d)
[ -n "${KEEP:-}" ] || trap 'rm -rf "$tmp"' EXIT
(sed '/^if use_module/,$d' "$src/hol.ml"
 echo "#use \"$here/names.ml\";;"
 sed '/^let check_axioms/,$d; s/^loads "\([^"]*\)";;.*/&\ndump_names "\1";;/' "$src/hol_lib.ml") > "$tmp/main.ml"
(cd "$src" && HOLLIGHT_DIR=$src NAMES_OUT=$tmp/up.txt ./ocaml-hol -I "$src" "$tmp/main.ml") > "$tmp/log" 2>&1 ||
  { tail -20 "$tmp/log"; exit 1; }
n=$(grep -c '^loads' "$src/hol_lib.ml"); m=$(cut -f1 "$tmp/up.txt" | sort -u | wc -l)
[ "$n" = "$m" ] || { echo "names of only $m of $n files"; tail -20 "$tmp/log"; exit 1; }
cd "$here/../.."
lake build HOL.Library.Core HOL.Proof.Lib HOL.Frontend.Commands > /dev/null
sed "s|NAMES_FILE|$tmp/lean.txt|" "$here/Names.lean" > "$tmp/Names.lean"
lake env lean "$tmp/Names.lean"
python3 "$here/compare.py" "$tmp/up.txt" "$tmp/lean.txt" "$here/counterparts.md"
