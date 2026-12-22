"""Usage: gencases.py HOL_LIGHT_DIR SEED N CASES SPECS

Write the cases for test/tactics/gen.py to CASES: the statements of the theorems of ind_types.ml,
the results of the definitions in SPECS, and random terms with their constructors.  SPECS gets
one specification per line: all of upstream's sources (with other names where they were used
before) and N random ones."""
import os, random, re, sys

src, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
R = random.Random(seed)
cases, specs = [], []

text = re.sub(r"\(\*(?!\)).*?\*\)", "", open(f"{src}/ind_types.ml").read(), flags=re.S)
seen = set()
for names in re.findall(r"^let ([\w', ]+?|\([\w', ]+\)) *=", text, re.M):
    for name in names.strip("()").split(","):
        name = name.strip()
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*_?[A-Z][\w']*|ISO|FNIL", name): continue
        if re.search(r"(_|^)(CONV|TAC|RULE|SMT_CONSTRUCTORS)$", name) or name in seen: continue
        seen.add(name)
        cases.append(f"str|stmt {name}")
for tydef in ["recspace_tydef"]:
    cases += [f"str|stmt(fst {tydef})", f"str|stmt(snd {tydef})"]

# --- the definitions in upstream's sources
used, used_types = set(), {"list", "option", "sum", "num", "bool", "prod", "fun", "ind"}
def adapt(spec):
    """Give new names to constructors and types that are used already."""
    toks = re.findall(r"[A-Za-z_0-9']+|\|\||[()\[\],;|]|[^\sA-Za-z_0-9'()\[\],;|]+", spec)
    ren = {}
    for i, t in enumerate(toks):
        if i + 1 < len(toks) and toks[i + 1] == "=" and (i == 0 or toks[i - 1] == ";"):
            n = t
            while n in used_types: n += "'"
            used_types.add(n); ren[t] = n
    out = []
    for i, t in enumerate(toks):
        if i > 0 and toks[i - 1] in ("=", "|"):
            n = t if re.match(r"\w", t) or t not in used else "Op"
            while n in used: n += "'"
            used.add(n); out.append(n)
        else: out.append(ren.get(t, t))
    return " ".join(out)
found = []
for d, dirs, files in sorted(os.walk(src)):
    for f in sorted(files):
        if f.endswith(".ml") and d + "/" + f != f"{src}/ind_types.ml":
            s = open(f"{d}/{f}", errors="replace").read()
            found += re.findall(r'define_type\s*\(?\s*"([^"]*)"', s)
specs += ["int = int_of num", "real = real_of int"]
used_types |= {"int", "real"}; used |= {"int_of", "real_of"}
for s in dict.fromkeys(" ".join(re.sub(r"\\\s*\n\s*", " ", s).split()) for s in found):
    specs.append(adapt(s))

# --- random definitions; `sig`: for each type its parameters and constructors
sig = {}
def atom(names):
    return R.choice(names + ["num", "bool", "A", "B"]) if names else R.choice(["num", "bool", "A", "B", "(num#A)", "(num)list", "(num->A)"])
def arg(names, d):
    k = R.randrange(14)
    if d == 0 or k < 7: return atom(names if R.random() < 0.6 else [])
    a = arg(names, d - 1)
    if k < 9: return f"({a})list"
    if k == 9: return f"({a})option"
    if k == 10: return f"({a} # {arg(names, d - 1)})"
    if k == 11: return f"({a} + {arg(names, d - 1)})"
    if k == 12 and sig:
        t = R.choice(list(sig)); n = len(sig[t][0])
        return f"({','.join([a] + [arg(names, 0) for _ in range(n - 1)])}){t}" if n else a
    return f"(num -> {a})" if R.random() < 0.15 else a
def spec(i):
    m = R.choice([1, 1, 1, 2, 2, 3])
    names = [f"rt{i}{c}" for c in "abc"[:m]]
    cls, sg = [], {}
    for n in names:
        cs = []
        for j in range(R.choice([1, 2, 2, 3, 3, 4, 6])):
            args = [arg(names, R.choice([0, 1, 1, 2])) for _ in range(R.choice([0, 0, 1, 1, 2, 3, 4]))]
            if j == 0 and R.random() < 0.95:
                args = [a for a in args if not any(x in a for x in names)]
            cs.append((f"{n.upper()}_{j}", args))
        cls.append(f"{n} = " + " | ".join(" ".join([c] + a) for c, a in cs)); sg[n] = cs
    tvs = sorted({v for cs in sg.values() for _, a in cs for x in a for v in re.findall(r"\b[AB]\b", x)})
    for n in names: sig[n] = (tvs, sg[n])
    return " ; ".join(cls)
first = len(specs)
for i in range(count): specs.append(spec(i))
open(sys.argv[5], "w").write("\n".join(specs) + "\n")
for i, s in enumerate(specs):
    tys = [c.split("=")[0].strip() for c in s.split(";")]
    cases += [f"str|dt_ind {i}", f"str|dt_rec {i}", f'str|stmt(cases "{tys[0]}")']
    for t in dict.fromkeys([tys[0], tys[-1]]):
        cases += [f'str|stmt(distinctness "{t}")', f'str|stmt(injectivity "{t}")']
cases += ["str|all_types()", "str|all_constants()"]

# --- terms with the constructors
sig2 = dict(sig, option=(["A"], [("NONE", []), ("SOME", ["A"])]), list=(["A"], [("NIL", []), ("CONS", ["A", "(A)list"])]))
n = [0]
def app(t, var):
    c, args = R.choice(sig2[t][1])
    r = c
    for _ in args:
        r += " " + var()
    return f"({r})" if args else r
def fresh():
    n[0] += 1; return f"v{n[0]}"
def shared(): return R.choice("xyzuvw")
def eq(t, var=shared): return f"{app(t, var)} = {app(t, var)}"
def bound(): return " ".join(R.sample("xyzuvw", R.randrange(1, 6)))
def conj():
    return " /\\ ".join(R.choice([f"{shared()} = {shared()}:num", f"{shared()} = SUC {shared()}", f"{R.randrange(3)} = {shared()}",
        f"P ({shared()}:num) ({shared()}:num)"]) for _ in range(R.randrange(1, 5)))
for i in range(3 * count):
    t = R.choice(list(sig2)); k = R.randrange(9)
    if k <= 1: cases.append(f"conv|{R.choice(['REWRITE_CONV[]', 'RECTYPE_C', 'RECTYPE_C'])}|{eq(t, fresh)}")
    elif k == 2: cases.append(f"conv|CONSTRUCTORS_DISTINCT_CONV|{eq(t, fresh)}")
    elif k in (3, 4):
        cls = " | ".join(f"{app(t, fresh)}{' when gg:bool' if R.random() < 0.2 else ''} -> {R.choice(['0', '1', 'e:num'])}" for _ in range(R.randrange(1, 5)))
        cases.append(f"conv|{R.choice(['REWRITE_CONV[]', 'MATCH_CONV'])}|{R.choice(['match %s with %s' % (app(t, fresh), cls), '(function %s) %s' % (cls, app(t, fresh))])}")
    elif k == 5: cases.append(f"conv|UNWIND_CONV|?{bound()}. {conj()}")
    elif k == 6: cases.append(f"conv|FORALL_UNWIND_CONV|!{bound()}. {conj()} ==> Q (x:num) (y:num) (z:num)")
    else:
        # q is one term built in two ways
        a, b = app(t, fresh), app(t, fresh)
        vs = re.findall(r"v\d+", a); ws = re.findall(r"v\d+", b)
        goal = f"{R.choice(vs)} = {R.choice(ws)}" if vs and ws and R.random() < 0.5 else "F"
        cases.append(f"str|smt [] `q = {a} /\\ r = {b} /\\ q = r ==> {goal}`")
open(sys.argv[4], "w").write("\n".join(cases) + "\n")
