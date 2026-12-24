#!/bin/bash
# Build the upstream HOL Light that the port follows; run it with `mise run upstream`.
set -euo pipefail
commit=a2a2741
: "${OPAMROOT:?run this with mise run upstream}" "${OPAMSWITCH:?}" "${HOL_LIGHT_DIR:?}"
gmp=$(mise where conda:gmp) pcre=$(mise where conda:pcre2)
# for zarith and camlp5; LD_RUN_PATH lets the results find the libraries without further settings
export CPATH=$gmp/include:$pcre/include LIBRARY_PATH=$gmp/lib:$pcre/lib LD_RUN_PATH=$gmp/lib:$pcre/lib
export PKG_CONFIG_PATH=$gmp/lib/pkgconfig:$pcre/lib/pkgconfig OPAMYES=1
[ -d "$HOL_LIGHT_DIR/.git" ] || git clone --filter=blob:none https://github.com/jrh13/hol-light "$HOL_LIGHT_DIR"
cd "$HOL_LIGHT_DIR"
git cat-file -e "$commit^{commit}" 2>/dev/null || git fetch origin
git checkout -q --detach "$commit"
[ -e "$OPAMROOT/config" ] || opam init --bare --no-setup --disable-sandboxing
opam switch list --short | grep -qx "$OPAMSWITCH" ||
  opam switch create "$OPAMSWITCH" ocaml-base-compiler.4.14.2 --no-install
opam install . --deps-only --assume-depexts
opam exec -- make
[ -x ocaml-hol ] || { echo "make did not build ocaml-hol"; exit 1; }
echo "HOL Light $commit is ready in $HOL_LIGHT_DIR"
