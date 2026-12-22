"""Usage: gen.py CASES ML_FILE LEAN_FILE PRELUDE_LEAN: write the test cases as OCaml and as Lean code."""
import re, sys

def read(f):
    for line in open(f):
        line = line.rstrip("\n")
        if line and not line.startswith("#"):
            yield line

def split(line):
    """Split at '|', but not in quotations beginning after the kind, and not in strings."""
    out, cur, quote, string = [], "", False, False
    for c in line:
        if c == "`": quote = not quote
        if c == '"' and not quote: string = not string
        if c == "|" and not quote and not string:
            out.append(cur); cur = ""
        else: cur += c
    return out + [cur]

def lean(e):
    parts = e.split("`")
    for i, p in enumerate(parts):
        if i % 2 == 0:
            strings = re.findall(r'"[^"]*"', p) # these are not changed
            p = re.sub(r'"[^"]*"', '""', p)
            p = re.sub(r"\bfun tm ->", "return fun tm =>", p) # a conversion
            p = re.sub(r"\bfun (\w+) ->", r"fun \1 =>", p)
            p = p.replace(";", ",").replace(" o ", " ∘ ").replace("()", "")
            p = re.sub(r"([\w'])([(\[])", r"\1 \2", p)
            parts[i] = re.sub('""', lambda _: strings.pop(0), p)
        else:
            parts[i] = "hol!`" + p + "`"
    return "".join(parts)

q = lambda t: "`" + t + "`"
ml_out, lean_out, names = [], [], []
for n, line in enumerate(read(sys.argv[1])):
    kind, *a = split(line)
    if kind == "thm":
        ml, ln = f"sthm ({a[0]})", f"sthm ({lean(a[0])})"
    elif kind == "str": ml, ln = a[0], lean(a[0])
    elif kind == "conv":
        ml = f"sthm (({a[0]}) {q(a[1])})"
        ln = f"sconv ({lean(a[0])}) {lean(q(a[1]))}"
    elif kind == "prove":
        ml = f"sthm (prove({q(a[0])},{a[1]}))"
        ln = f"sthm (prove ({lean(q(a[0]))}, {lean(a[1])}))"
    elif kind == "goal":
        ml = f"(let _ = g {q(a[0])} in " + "".join(f"let _ = {s} in " for s in a[1:]) + "sgoals (p()))"
        ln = f"sgoals (do discard <| g {lean(q(a[0]))}; " + "".join(f"discard <| {lean(s)}; " for s in a[1:]) + "p)"
    elif kind == "inst":
        ml, ln = f"smatch [] {q(a[0])} {q(a[1])}", f"smatch [] {lean(q(a[0]))} {lean(q(a[1]))}"
    elif kind == "instl":
        ml = f"smatch [{q(a[0])}] {q(a[1])} {q(a[2])}"
        ln = f"smatch [{lean(q(a[0]))}] {lean(q(a[1]))} {lean(q(a[2]))}"
    elif kind == "unify":
        vs = [q(v.strip()) for v in a[0].split(";")]
        ml = f"sinst (term_unify [{'; '.join(vs)}] {q(a[1])} {q(a[2])})"
        ln = f"sunify [{', '.join(map(lean, vs))}] {lean(q(a[1]))} {lean(q(a[2]))}"
    elif kind == "tyunify":
        ml = f"sinst (term_type_unify {q(a[0])} {q(a[1])} ([],[],[]))"
        ln = f"styunify {lean(q(a[0]))} {lean(q(a[1]))}"
    else: sys.exit("bad case: " + line)
    ml_out.append(f"case {n} (fun () -> {ml});;")
    lean_out.append(f"def case{n} : HolM String := {ln}")
    names.append(f"case{n}")
open(sys.argv[2], "w").write("\n".join(ml_out) + "\n")
open(sys.argv[3], "w").write(open(sys.argv[4]).read() + "\n".join(lean_out) + "\n\n" +
    "set_option maxRecDepth 100000 in\ndef _root_.main : IO Unit := runCases [" + ", ".join(names) + "]\n")
