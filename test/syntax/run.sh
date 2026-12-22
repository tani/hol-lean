#!/bin/bash
# Usage: run.sh HOL_LIGHT_DIR
# Compare parser and printer with a built upstream HOL Light.  See README.md.
set -euo pipefail
if [ $# -ne 1 ]; then sed -n 2,3p "$0"; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
[ -x "$src/ocaml-hol" ] || { echo "$src/ocaml-hol not found: run make there"; exit 2; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
printf '#use "%s/hol.ml";;\n#use "%s/dump.ml";;\n' "$src" "$here" > "$tmp/main.ml"
echo "loading HOL Light (about a minute)"
(cd "$src" && HOLLIGHT_DIR=$src ORC_DIR=$here ORC_OUT=$tmp/cases \
  ./ocaml-hol -I "$src" "$tmp/main.ml") > "$tmp/log" 2>&1
grep -q '^DUMPED' "$tmp/log" || { tail "$tmp/log"; exit 1; }
cd "$here/../.."
lake build HOL.Proof.Fusion > /dev/null
lake env lean --run "$here/Check.lean" "$tmp/cases"
