"""Usage: gencases.py HOL_LIGHT_DIR SEED N: cases for test/tactics/gen.py.

The statements of the theorems of sets.ml; N problems for SET_RULE and SET_TAC from the libraries of
HOL Light, and about 2N random cases: reading and printing of sets, SET_RULE, rewriting."""
import glob, random, re, sys

def source(path):
    return re.sub(r"\(\*(?!\)).*?\*\)", " ", open(path, errors="replace").read(), flags=re.S)
R = random.Random(int(sys.argv[2]))
N = int(sys.argv[3])

NOT_THM = re.compile(r"SET_TAC|SET_RULE|HAS_SIZE_CONV|(dest|is|mk)_(setenum|fset)|new_(co)?inductive_set")
s = source(f"{sys.argv[1]}/sets.ml")
for names in re.findall(r"^let ([\w', ]+?) *=", s, re.M):
    for name in names.split(","):
        if not NOT_THM.fullmatch(name.strip()) and " " not in name.strip(): print(f"str|stmt {name.strip()}")
# theorems with a short proof by automatic tactics, for SMT with statistics
for tm in re.findall(r"= prove\s*\(\s*`([^`]*)`,\s*(?:SET_TAC|SMT_TAC|MESON_TAC)\s*\[[^\]`]*\]\)", s):
    print(f"str|smt [] `{' '.join(tm.split())}`")

# --- SET_RULE and SET_TAC on problems from the libraries
rules, goals = {}, {}
for path in sorted(sum([glob.glob(f"{sys.argv[1]}/{d}/*.ml") for d in ["Library", "100", "Examples", "Multivariate"]], [])) + \
            [f"{sys.argv[1]}/{f}.ml" for f in ["iterate", "cart"]]:
    t = source(path)
    ok = lambda tm: not re.search(r"\^|dimindex|:real|interval|--|&|pow|\bvec\b|norm|\$|%|\bdot\b", tm)
    for tm in re.findall(r"\bSET_RULE\s*\(?\s*`([^`]*)`", t):
        if ok(tm): rules[" ".join(tm.split())] = None
    for tm in re.findall(r"prove\s*\(\s*`([^`]*)`,\s*(?:REPEAT STRIP_TAC THEN )?(?:ASM )?SET_TAC\s*\[\]\)", t):
        if ok(tm): goals[" ".join(tm.split())] = None
def sample(l, n): return R.sample(list(l), min(n, len(l)))
for tm in sample(rules, N): print(f"str|setr `{tm}`")
for tm in sample(goals, N // 3): print(f"thm|prove(`{tm}`,REPEAT STRIP_TAC THEN ASM SET_TAC[])")

# --- random terms, to read and print
def num(): return R.choice(["0", "1", "2", "x", "y", "n", "SUC x", "x + 1", "x + y", "CARD s"])
def patt(d):
    k = R.randrange(6)
    return [lambda: R.choice("xyz"), lambda: "f x", lambda: "x,y", lambda: "x + y", lambda: "x,y,z",
            lambda: "g x y"][k]()
def prop(d):
    if d <= 0: return R.choice(["P x", "Q x y", "T", "x < y", "x = y", "x IN s", "x < 3"])
    a = lambda: prop(d - 1)
    return R.choice([lambda: f"({a()} /\\ {a()})", lambda: f"({a()} \\/ {a()})", lambda: f"(~{a()})",
        lambda: f"(!{R.choice('xyz')}. {a()})", lambda: f"(?{R.choice('xyz')}. {a()})", lambda: f"({num()} IN {sets(d - 1)})",
        lambda: f"({sets(d - 1)} SUBSET {sets(d - 1)})", lambda: f"({sets(d - 1)} = {sets(d - 1)})",
        lambda: f"FINITE {sets(d - 1)}", lambda: f"({sets(d - 1)} HAS_SIZE {R.randrange(4)})", lambda: prop(0)])()
def sets(d):
    """A term of type num->bool"""
    if d <= 0: return R.choice(["s", "t", "{}", "(:num)", f"{{{num()}}}", f"{{{num()},{num()}}}", "{x | x < 3}"])
    a = lambda: sets(d - 1)
    return R.choice([lambda: f"({a()} UNION {a()})", lambda: f"({a()} INTER {a()})", lambda: f"({a()} DIFF {a()})",
        lambda: f"({num()} INSERT {a()})", lambda: f"({a()} DELETE {num()})", lambda: f"(IMAGE SUC {a()})",
        lambda: f"UNIONS {{{a()},{a()}}}", lambda: f"INTERS {{{a()} | {prop(d - 1)}}}",
        lambda: f"{{{R.choice('xyn')} | {prop(d - 1)}}}", lambda: f"{{x + y | {prop(d - 1)}}}",
        lambda: f"{{x + n | {R.choice(['x', 'n', 'x,n'])} | {prop(d - 1)}}}",
        lambda: f"{{x | {R.choice(['x', 'x,y'])} | {prop(d - 1)}}}",
        lambda: "{" + ",".join(num() for _ in range(R.randrange(5))) + "}", lambda: a()])()
def anyset(d):
    return sets(d) if R.random() < 0.6 else R.choice([f"{{{patt(d)} | {prop(d)}}}", f"({sets(d)} CROSS {sets(d)})",
        f"{{{sets(d)},{sets(d)}}}", f"{{{patt(d)} | x,y | {prop(d)}}}"])
def strip(t): # often without the outer brackets, and sometimes without others
    if t[0] == "(" and t[-1] == ")" and t[1] != ":" and R.random() < 0.8:
        d = 0
        for i, c in enumerate(t):
            d += (c == "(") - (c == ")")
            if d == 0: return t[1:-1] if i == len(t) - 1 else t
    return t
SETTHMS = "[IN_INSERT; NOT_IN_EMPTY; IN_UNION; IN_INTER; IN_DIFF; IN_DELETE; IN_UNIV; IN_IMAGE; IN_ELIM_THM; IN_UNIONS; IN_INTERS; EXTENSION; SUBSET]"
for _ in range(N):
    d = R.randrange(4)
    print(f"str|tm `{strip(anyset(d) if R.random() < 0.6 else prop(d))}`")
for _ in range(N // 3):
    print(f"thm|by_conv (REWRITE_CONV{SETTHMS}) `{strip(prop(R.randrange(1, 4)))}`")

# --- random statements about sets that hold in small models, and some that do not
OPS = {"UNION": lambda a, b: a | b, "INTER": lambda a, b: a & b, "DIFF": lambda a, b: a & ~b}
def bset(d):
    if d == 0 or R.random() < 0.2:
        k = R.randrange(12)
        if k < 8: return (R.choice("stu"),)
        return [("{}",), ("(:A)",), ("{a}",), ("{b}",)][k - 8]
    k = R.randrange(9)
    if k < 6: return (R.choice(["UNION", "INTER", "DIFF"]), bset(d - 1), bset(d - 1))
    return ("INSERT" if k == 6 else "DELETE", bset(d - 1), R.choice("ab"))
def ev(e, m):
    if len(e) == 1: return {"{}": 0, "(:A)": 15, "{a}": 1 << m["a"], "{b}": 1 << m["b"]}.get(e[0], m.get(e[0]))
    if e[0] in OPS: return OPS[e[0]](ev(e[1], m), ev(e[2], m))
    x = 1 << m[e[2]]
    return ev(e[1], m) | x if e[0] == "INSERT" else ev(e[1], m) & ~x
def show(e):
    if len(e) == 1: return e[0]
    if e[0] == "INSERT": return f"({e[2]} INSERT {show(e[1])})"
    return f"({show(e[1])} {e[0]} {e[2] if e[0] == 'DELETE' else show(e[2])})"
def lit():
    k = R.randrange(8)
    A, B = bset(R.randrange(3)), bset(R.randrange(3))
    x = R.choice("ab")
    if k < 2: return f"{show(A)} = {show(B)}", lambda m: ev(A, m) == ev(B, m)
    if k < 5: return f"{show(A)} SUBSET {show(B)}", lambda m: ev(A, m) & ~ev(B, m) == 0
    if k == 5: return f"DISJOINT {show(A)} {show(B)}", lambda m: ev(A, m) & ev(B, m) == 0
    if k == 6: return f"{x} IN {show(A)}", lambda m: ev(A, m) >> m[x] & 1 == 1
    return f"~({x} IN {show(A)})", lambda m: ev(A, m) >> m[x] & 1 == 0
MODELS = [{**{v: R.randrange(16) for v in "stu"}, **{v: R.randrange(4) for v in "ab"}} for _ in range(300)]
count = 0
while count < N:
    ps = [lit() for _ in range(R.randrange(3))]
    c, cv = lit()
    ms = [m for m in MODELS if all(p[1](m) for p in ps)]
    valid = all(cv(m) for m in ms)
    if not valid and R.random() > 0.002 or len(ms) < 10: continue
    if all(cv(m) for m in MODELS) and R.random() < 0.6: continue # not too many trivial ones
    text = " /\\ ".join(p[0] for p in ps) + (" ==> " if ps else "") + c
    print(f"str|setr `!s t u:A->bool. {text}`")
    count += 1
