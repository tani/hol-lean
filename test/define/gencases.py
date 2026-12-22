"""Usage: gencases.py HOL_LIGHT_DIR SEED N: cases for test/tactics/gen.py.

The statements of the theorems of cart.ml and define.ml; about 2N terms with finite Cartesian products;
N random definitions; 4N of the recursive definitions in the sources of HOL Light, which are all if N = 300."""
import glob, random, re, sys

def source(path):
    return re.sub(r"\(\*(?!\)).*?\*\)", " ", open(path, errors="replace").read(), flags=re.S)
R = random.Random(int(sys.argv[2]))
N = int(sys.argv[3])
one = lambda s: " ".join(s.split())

NOT_THM = re.compile(r"DIMINDEX_CONV|DIMINDEX_TAC|HAS_SIZE_DIMINDEX_RULE|define|instantiate_casewise_recursion|"
                     r"pure_prove_recursive_function_exists|prove_general_recursive_function_exists")
srcs = [source(f"{sys.argv[1]}/{f}.ml") for f in ["cart", "define"]]
for s in srcs:
    for names in re.findall(r"^let ([\w', \n]+?) *(?:: *\w+ *)?=", s, re.M):
        for name in names.split(","):
            if not NOT_THM.fullmatch(name.strip()): print(f"str|stmt {name.strip()}")
for s in srcs:
    for ths, tm in re.findall(r"\b(?:MESON|SMT)\s*\[([\w; \n]*)\]\s*`([^`]*)`", s):
        print(f"str|smt [{one(ths)}] `{one(tm)}`")
    for tm in re.findall(r"\bARITH_RULE\s*`([^`]*)`", s): print(f"thm|ARITH_RULE `{one(tm)}`")

# --- recursive definitions of the sources
defs = {}
exists = {}
for path in sorted(glob.glob(f"{sys.argv[1]}/**/*.ml", recursive=True)):
    if re.search(r"/(hol|Help|unit_tests|bignum)", path[len(sys.argv[1]):]): continue
    s = source(path)
    for tm in re.findall(r"\b(?:define|new_recursive_definition\s+\w+)\s*`([^`]*)`", s): defs[one(tm)] = None
    for tm in re.findall(r"recursive_function_exists\s*`([^`]*)`", s): exists[one(tm)] = None
# these cases come last, as they define constants with names like variables
last = [f"str|defn `{tm}`" for tm in defs] + [f"str|defn3 `{tm}`" for tm in exists]

# --- random definitions
rnd = []
def pat(ty, vs, d=1):
    def new(p):
        v = f"{p}{len(vs)}"
        vs.append((v, ty if p != "h" else ty[1]))
        return v
    if ty == "num":
        k = R.randrange(12)
        if k < 2: return "0"
        if k < 5: return f"(SUC {new('n')})"
        if k < 9: return new("n")
        return [f"({new('n')} + {R.randrange(1,4)})", "1", f"(2 * {new('n')})"][k - 9] if k != 11 or R.random() < .5 else f"(2 * {new('n')} + 1)"
    if ty[0] == "list":
        k = R.randrange(8)
        if k < 2: return "[]"
        if k < 5: return f"(CONS {pat(ty[1], vs, d)} {new('l')})" if d else new("l")
        if k == 5: return f"[{pat(ty[1], vs, 0)}]"
        return new("l")
    if R.random() < .3: return new("p")
    return f"({pat(ty[1], vs, d)},{pat(ty[2], vs, d)})"
def show(ty): return "num" if ty == "num" else f"({show(ty[1])})list" if ty[0] == "list" else f"({show(ty[1])}#{show(ty[2])})"
def arg(ty, vs, d, call):
    """An expression of the type, often a variable, so that a recursive call is on something smaller."""
    c = [v for v, t in vs if t == ty]
    if c and R.random() < .7: return R.choice(c)
    if ty == "num": return expr(d - 1, vs, None if R.random() < .85 else call)
    if ty[0] == "list": return R.choice(["[]", f"(CONS {arg(ty[1], vs, 0, call)} {R.choice(c) if c else '[]'})"] + ([f"(TL {R.choice(c)})"] if c else []))
    return f"({arg(ty[1], vs, 0, call)},{arg(ty[2], vs, 0, call)})"
def expr(d, vs, call):
    ns = [v for v, t in vs if t == "num"]
    ls = [v for v, t in vs if t != "num" and t[0] == "list"]
    k = R.randrange(14 if d > 0 else 3)
    if call and R.random() < .4: return "(" + call[0] + " " + " ".join(arg(t, vs, d, call) for t in call[1]) + ")"
    if k < 3: return R.choice(ns + [str(R.randrange(4))])
    a = lambda: expr(d - 1, vs, call)
    v = f"k{len(vs)}"
    if k < 5: return f"({a()} + {a()})"
    if k == 5: return f"({a()} - {R.randrange(1, 4)})"
    if k == 6: return f"({a()} DIV 2)"
    if k < 10: return f"(if {expr(0, vs, None)} {R.choice(['=', '<', '<='])} {expr(0, vs, None)} then {a()} else {a()})"
    if k == 10:
        b = expr(d - 1, vs + [(v, "num")], call)
        return f"(match {expr(0, vs, None)} with 0 -> {a()} | SUC {v} -> {b})"
    if k == 11: return f"(let {v} = {a()} in {expr(d - 1, vs + [(v, 'num')], call)})"
    if k == 12: return f"(nsum(0..{expr(0, vs, None)}) (\\{v}. {expr(d - 1, vs + [(v, 'num')], call)}))"
    if ls: return f"(match {R.choice(ls)} with [] -> {a()} | CONS {v} m{v} -> {expr(d - 1, vs + [(v, 'num'), ('m' + v, ('list', 'num'))], call)} | _ -> 0)"
    return f"(LENGTH(MAP (\\{v}. {a()}) [{a()}]))"
TYPES = ["num", "num", "num", ("list", "num"), ("list", "num"), ("prod", "num", "num"), ("prod", "num", ("list", "num"))]
for i in range(N):
    f = f"rnd{i}"
    tys = [R.choice(TYPES) for _ in range(R.choice([1, 1, 2, 2, 3]))]
    ty = "->".join(map(show, tys + ["num"]))
    cl = []
    for _ in range(R.choice([1, 2, 2, 3])):
        vs = []
        ps = [pat(t, vs) for t in tys]
        q = "!" + " ".join(v for v, _ in vs) + ". " if vs and R.random() < .5 else ""
        cl.append(f"({q}{f} {' '.join(ps)} = {expr(2, vs, (f, tys))})")
    cl[0] = cl[0].replace(f + " ", f"({f}:{ty}) ", 1)
    c = " /\\ ".join(cl)
    k = R.randrange(10)
    if k < 6: rnd.append(f"str|defn `{c}`")
    else: rnd.append(f"str|defn{R.randrange(1, 4)} `?{f}:{ty}. {c.replace(f'({f}:{ty})', f, 1)}`")

# --- finite Cartesian products: terms from the libraries, read and printed
terms = {}
for path in sorted(sum([glob.glob(f"{sys.argv[1]}/{d}/*.ml") for d in ["Library", "Examples", "Multivariate"]], [])) + [f"{sys.argv[1]}/cart.ml"]:
    for tm in re.findall(r"`([^`]*)`", source(path)):
        if tm.strip()[:1] not in ("", ";", ":") and re.search(r"\$|\blambda\b|pastecart|PCROSS|dimindex|\^[A-Z]|[a-z]cart", tm) and \
           not re.search(r"--->|%|complex|Cx|\\\"|\bdot\b|_c\b|\bvec\b|\*\*|\{\}|\bword|HEVERY", tm) and len(tm) < 500:
            terms[one(tm)] = None
for tm in R.sample(list(terms), min(N, len(terms))): print(f"str|tm `{tm}`")
def finty(d):
    k = R.randrange(10)
    if k < 6 or d == 0: return str(R.choice([1, 2, 3, 4, 5, 8, 31, 32, 64, 100, R.randrange(1, 5000)]))
    return [f"({finty(d-1)})tybit0", f"({finty(d-1)})tybit1", "N", f"({finty(d-1)},{finty(d-1)})finite_sum"][k - 6]
for _ in range(N // 3):
    t = finty(1)
    print(f"thm|by_conv (DIMINDEX_CONV) `dimindex(:{t})`")
    print(f"thm|by_conv (DIMINDEX_CONV) `dimindex(s:{finty(1)}->bool)`")
    print(f"thm|HAS_SIZE_DIMINDEX_RULE `:{finty(1)}`")
    print(f"thm|by_conv (REWRITE_CONV[DIMINDEX_FINITE_SUM; DIMINDEX_FINITE_PROD; DIMINDEX_FINITE_DIFF; DIMINDEX_CLAUSES; ARITH]) "
          f"`dimindex(:({finty(1)},{finty(0)})finite_{R.choice(['sum', 'prod', 'diff'])})`")
last = [last[i] for i in sorted(R.sample(range(len(last)), min(4 * N, len(last))))]
print("\n".join(rnd + last))
