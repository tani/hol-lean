#!/bin/bash
# Usage: extract.sh HOL_LIGHT_DIR
# Print, as plain OCaml, the part of the upstream kernel that is under test:
#  * the list functions of lib.ml used by it, selected by name;
#  * fusion.ml from the opening of `module Hol` up to (excluding) `term_union`,
#    without the signature, so that the constructors are accessible.
# The text is upstream's; the only edit is that the infix `f o g`, which needs
# the upstream camlp5 syntax extension, is expanded to a lambda.
set -euo pipefail
src=$1
for f in tl map can itlist forall exists length filter mem insert union subtract \
         assoc rev_assocd qmap; do
  awk -v f="$f" '
    !on && ($0 ~ "^let (rec )?" f " ") { on = 1; found = 1 }
    on { print }
    on && /;;[ \t]*$/ { exit }
    END { if (!found) { print "lib.ml: no definition of " f > "/dev/stderr"; exit 1 } }
  ' "$src/lib.ml"
done
awk '
  /^module Hol : Hol_kernel = struct/ { on = 1; found = 1; next }
  /^  let rec term_union / { if (on) end = 1; exit }
  on { print }
  END { if (!found || !end) {
          print "fusion.ml: unexpected layout" > "/dev/stderr"; exit 1 } }
' "$src/fusion.ml" | sed -E 's/\((\w+) o (\w+)\)/(fun x__ -> \1 (\2 x__))/g'
