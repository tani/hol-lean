"""Usage: gencases.py HOL_LIGHT_DIR: cases for test/tactics/gen.py from the sources of HOL Light.

The statements of the theorems of pair.ml, nums.ml, recursion.ml and arith.ml, and all
theorems up to arith.ml that are proved by MESON_TAC alone, with the number of inferences."""
import re, sys

def source(f):
    # comments do not nest here; "(*" also begins the operator "( * )" written "(*)"
    return re.sub(r"\(\*(?!\)).*?\*\)", "", open(f"{sys.argv[1]}/{f}.ml").read(), flags=re.S)

for f in ["pair", "nums", "recursion", "arith"]:
    for names, value in re.findall(r"^let ([\w', ]+?|\([\w', ]+\)) *= *(\S*)", source(f), re.M):
        for name in names.strip("()").split(","):
            name = name.strip()
            if not re.fullmatch(r"_?[A-Z_][\w']*|mk_pair_def|prod_tybij|pair_\w+|num_[A-Z]\w+|minimal", name): continue
            if re.search(r"_(CONV|TAC|RULE)$|^LE_IMP$|^LET_TAC$", name): continue
            print(f"str|stmt {name}")
for f in ["class", "trivia", "pair", "nums", "recursion", "arith"]:
    for tm, ths in re.findall(r"prove\s*\(\s*`([^`]*)`,\s*MESON_TAC\s*\[([^\]]*)\]\)", source(f)):
        if re.search(r"\bfst\b|\bsnd\b|`", ths): continue
        print(f"str|mes [{' '.join(ths.split())}] `{' '.join(tm.split())}`")
