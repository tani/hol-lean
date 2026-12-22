"""Usage: gencases.py HOL_LIGHT_DIR: cases for test/tactics/gen.py from the sources of HOL Light.

The theorems up to arith.ml that are proved by SMT, SMT_TAC or MESON_TAC alone, to be proved by
SMT and (tautologies of any kind) SAT_RULE, with statistics of the search."""
import re, sys

def source(f):
    # comments do not nest here; "(*" also begins the operator "( * )" written "(*)"
    return re.sub(r"\(\*(?!\)).*?\*\)", "", open(f"{sys.argv[1]}/{f}.ml").read(), flags=re.S)

for f in ["class", "trivia", "sat", "pair", "nums", "recursion", "arith"]:
    s = source(f)
    for tm, tac, ths in re.findall(r"prove\s*\(\s*`([^`]*)`,\s*(MESON|SMT)_TAC\s*\[([^\]]*)\]\)", s):
        if re.search(r"\bfst\b|\bsnd\b|`", ths): continue
        print(f"str|smt [{' '.join(ths.split())}] `{' '.join(tm.split())}`")
    for ths, tm in re.findall(r"\b(?:MESON|SMT)\s*\[([^\]]*)\]\s*`([^`]*)`", s):
        print(f"str|smt [{' '.join(ths.split())}] `{' '.join(tm.split())}`")
for f in ["bool", "theorems", "class", "trivia", "canon", "meson", "sat", "pair", "arith"]:
    for tm in re.findall(r"\b(?:TAUT|ITAUT)\s*`([^`]*)`", source(f)):
        print(f"str|sat `{' '.join(tm.split())}`")
