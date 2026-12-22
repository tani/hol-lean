#!/bin/bash
# Usage: run.sh HOL_LIGHT_DIR [ROUNDS [SEED]]
# Compare HOL/Spec/Syntax.lean with upstream's fusion.ml.  See README.md.
set -euo pipefail
if [ $# -lt 1 ]; then sed -n 2,3p "$0"; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
rounds=${2:-2000}
seed=${3:-1}
command -v ocamlc >/dev/null || { echo "ocamlc not found (apt-get install ocaml-nox)"; exit 2; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
bash "$here/extract.sh" "$src" > "$tmp/oracle.ml"
cat "$here/gen.ml" >> "$tmp/oracle.ml"
(cd "$tmp" && ocamlc -w -a -o oracle oracle.ml)
"$tmp/oracle" "$seed" "$rounds" > "$tmp/cases"
cd "$here/../.."
lake build HOL.Spec.Syntax >/dev/null
lake env lean --run "$here/Check.lean" "$tmp/cases"
