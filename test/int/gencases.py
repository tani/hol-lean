"""Usage: gencases.py HOL_LIGHT_DIR SEED N: cases for test/tactics/gen.py.

The statements of the theorems of real.ml, calc_rat.ml and int.ml; the theorems of these files that
are proved by one automatic tactic, for SMT with statistics; 2N problems for the decision
procedures from the libraries of HOL Light, and N random cases."""
import random, re, sys

def source(f):
    return re.sub(r"\(\*(?!\)).*?\*\)", " ", open(f"{sys.argv[1]}/{f}.ml", errors="replace").read(), flags=re.S)
R = random.Random(int(sys.argv[2]))
N = int(sys.argv[3])

# --- theorems
NOT_THM = re.compile(r".*_(CONV|TAC|RULE|ARITH|RING|FIELD|THM1)$|(REAL|INT)_(ARITH|RING|FIELD)$|INT_OF_REAL_THM$|"
  r"ARITH_RULE$|.*_(cofactors|list|convs|intconst|arith|const)$|(is|dest|mk)_intconst$|smt_linear$|REAL_LET?_IMP$|prioritize_\w+$|GEN_REAL_ARITH$")
for f in ["real", "calc_rat", "int"]:
    s = source(f)
    for names, rhs in re.findall(r"^let (?:rec )?([\w', ]+?) *=\s*(\w*)", s, re.M):
        for name in names.split(","):
            if not NOT_THM.match(name.strip()) and name != "pth" and " " not in name.strip(): print(f"str|stmt {name.strip()}")
    print(f'str|prio "{"int" if f == "int" else "real"}"')
    for tm, tac, ths in re.findall(r"prove\s*\(\s*`([^`]*)`,\s*(MESON|SMT|REAL_ARITH|INT_ARITH|ARITH|ASM_ARITH)_TAC\s*(?:\[([^\]]*)\])?\)", s):
        if re.search(r"\bpth|\bth\b|`|RULE|ARITH", ths): continue
        print(f"str|smt [{' '.join(ths.split())}] `{' '.join(tm.split())}`")

# --- the decision procedures on problems from the libraries
import glob
corpus = {}
for path in sorted(glob.glob(sys.argv[1] + "/Library/*.ml") + glob.glob(sys.argv[1] + "/100/*.ml") +
                   glob.glob(sys.argv[1] + "/Examples/*.ml") + glob.glob(sys.argv[1] + "/Multivariate/*.ml")) + \
            [sys.argv[1] + f"/{f}.ml" for f in ["real", "calc_rat", "int", "sets", "iterate", "cart", "define"]]:
    for rule, tm in re.findall(r"\b(ARITH_RULE|INT_ARITH|REAL_ARITH|INTEGER_RULE|NUMBER_RULE|REAL_FIELD|INT_RING|"
                               r"REAL_RING|NUM_RING)\s*\(?\s*`([^`]*)`", source(path[len(sys.argv[1]) + 1:-3])):
        if not re.search(r"\^|dimindex", tm): # types of finite Cartesian products
            corpus.setdefault(rule, {})[" ".join(tm.split())] = None
def sample(rule, n):
    l = list(corpus[rule])
    return R.sample(l, min(n, len(l)))
FORMS = {"REAL_ARITH": "str|arith `%s`"}
for prio, rules in [("num", ["ARITH_RULE", "NUMBER_RULE", "NUM_RING"]), ("int", ["INT_ARITH", "INTEGER_RULE", "INT_RING"]),
                    ("real", ["REAL_ARITH", "REAL_FIELD", "REAL_RING"])]:
    print(f'str|prio "{prio}"')
    for rule, share in zip(rules, [N // 3, N // 6, N // 6]):
        for tm in sample(rule, share):
            print(FORMS.get(rule, f"thm|{rule} `%s`") % tm)
            if rule.endswith("ARITH") or rule == "ARITH_RULE":
                if R.random() < 0.3: print(f"str|smt [] `{tm}`")

# --- random cases
def nat():
    k = R.randrange(12)
    return 0 if k == 0 else 1 if k == 1 else R.getrandbits(100) if k == 2 else \
        (1 << R.randrange(40)) - R.randrange(2) if k == 3 else R.randrange(1000) if k < 7 else R.randrange(12)
def ilit():
    n = nat()
    k = R.randrange(40)
    if k == 0: return R.choice(["x", "&n", "-- &0", "-- x", "&(SUC 0)"])
    return f"&{n}" if n == 0 or R.random() < 0.55 else f"-- &{n}"
def rlit():
    k = R.randrange(10)
    if k < 3: return ilit()
    if k == 3: return R.choice(["#1.25", "#0.5", "#3.0", "-- #0.75", "#12.0625"])
    a, b = nat(), nat()
    if R.random() < 0.8:
        from math import gcd
        g = gcd(a, b) or 1
        a, b = a // g, b // g
        if b == 1: return f"&{a}"
    return f"{R.choice(['', '-- '])}&{a} / &{b}"
def small(real):
    s = R.choice([f"&{R.randrange(9)}", f"-- &{R.randrange(1, 9)}"])
    return R.choice([s, s, "&1 / &2", "-- &2 / &3", "#2.5"]) if real else s
def expr(d, real):
    if d == 0 or R.random() < 0.15: return small(real) if R.random() < 0.93 else R.choice("xy")
    a = lambda: expr(d - 1, real)
    return R.choice([lambda: f"({a()} + {a()})", lambda: f"({a()} - {a()})", lambda: f"({a()} * {a()})",
        lambda: f"(-- {a()})", lambda: f"(abs ({a()}))", lambda: f"({a()} pow {R.randrange(4)})",
        lambda: f"(max ({a()}) ({a()}))", lambda: f"(min ({a()}) ({a()}))",
        lambda: f"({a()} / {a()})" if real else f"({a()} div {a()})",
        lambda: f"(inv ({a()}))" if real else f"({a()} rem {a()})",
        lambda: f"({'real_sgn' if real else 'int_sgn'} ({a()}))",
        lambda: f"(if {a()} {R.choice(['<', '<=', '=', '>', '>='])} {a()} then {a()} else {a()})"])()
def poly(d, real):
    if d == 0 or R.random() < 0.15: return R.choice(["x", "y", "z", "x", "y", small(real), "f x", "&n"])
    a = lambda: poly(d - 1, real)
    return R.choice([lambda: f"({a()} + {a()})", lambda: f"({a()} - {a()})", lambda: f"({a()} * {a()})",
                     lambda: f"(-- {a()})", lambda: f"({a()} pow {R.randrange(4)})"] +
                    ([lambda: f"({a()} / &{R.randrange(6)})", lambda: f"(inv ({a()}))"] if real else []))()
REL = ["<", "<=", "=", ">", ">="]
def lin(d, ty, dm):
    """Terms of linear arithmetic, over num, int and real"""
    con = lambda: str(R.randrange(7)) if ty == "num" else f"&{R.randrange(7)}"
    if d == 0 or R.random() < 0.2: return R.choice(["x", "y", "z", "x", con()] + (["&n"] if ty != "num" else []))
    a = lambda: lin(d - 1, ty, dm)
    k = f"{R.randrange(1, 5)}" if ty == "num" else f"&{R.randrange(1, 5)}"
    l = [lambda: f"({a()} + {a()})"] * 3 + [lambda: f"({a()} - {a()})", lambda: f"({k} * {a()})",
         lambda: f"(if {a()} <= {a()} then {a()} else {a()})"]
    if ty == "num": l += [lambda: f"(SUC {a()})", lambda: f"(PRE {a()})", lambda: f"(MAX ({a()}) ({a()}))", lambda: f"(MIN ({a()}) ({a()}))"]
    else: l += [lambda: f"(-- {a()})", lambda: f"(abs ({a()}))", lambda: f"(max ({a()}) ({a()}))", lambda: f"(min ({a()}) ({a()}))"]
    if dm:
        if ty == "num": l += [lambda: f"({a()} DIV {k})", lambda: f"({a()} MOD {k})"]
        if ty == "int": l += [lambda: f"({a()} div {k})", lambda: f"({a()} rem {k})"]
    return R.choice(l)()
def formula(d, ty, dm=False):
    if d == 0: return f"{lin(1, ty, dm)} {R.choice(REL)} {lin(1, ty, dm)}"
    a = lambda: formula(d - 1, ty, dm)
    return R.choice([lambda: f"({a()} /\\ {a()})", lambda: f"({a()} \\/ {a()})", lambda: f"({a()} ==> {a()})",
            lambda: f"({a()} <=> {a()})", lambda: f"~({a()})", lambda: f"(!x. {a()})",
            lambda: f"(if {a()} then {a()} else {a()})"])()
T = lambda t, w: w.replace("#", t)
def true(ty, dm):
    """Formulas that hold, or hold for some types only"""
    a, b, c = (f"({lin(R.randrange(2), ty, dm)})" for _ in range(3))
    o = "1" if ty == "num" else "&1"
    mx, mn = ("MAX", "MIN") if ty == "num" else ("max", "min")
    l = [f"{a} < {b} /\\ {b} <= {c} ==> {a} < {c}", f"{a} <= {b} \\/ {b} <= {a}", f"{a} < {b} ==> {a} + {o} <= {b}",
         f"({a} = {b}) <=> {a} <= {b} /\\ {b} <= {a}", f"{mn} {a} ({mn} {b} {c}) <= {c}", f"~({a} < {b}) <=> {b} <= {a}",
         f"{mx} {a} {b} >= {R.choice([a, b])}", f"{mn} {a} {b} + {mx} {a} {b} = {a} + {b}", f"{a} <= {b} ==> ?w. {b} = {a} + w",
         f"{a} < {b} /\\ {b} < {c} ==> {a} + {o} < {c}"]
    if ty == "num": l += [f"{a} <= {b} ==> {b} - {a} + {a} = {b}", f"0 < {a} ==> SUC(PRE {a}) = {a}", f"{a} - {b} - {c} = {a} - ({b} + {c})",
                          f"2 * {a} DIV 2 = {a}", f"{a} = 4 * {a} DIV 4 + {a} MOD 4", f"EVEN {a} \\/ ODD {a}"]
    else: l += [f"abs({a} + {b}) <= abs {a} + abs {b}", f"abs({a} - {c}) <= abs({a} - {b}) + abs({b} - {c})"]
    if ty == "int": l += [f"{a} = {a} div &4 * &4 + {a} rem &4", f"{a} rem &3 < &3", f"&2 * {a} = &2 * {b} + &1 ==> F",
                          f"(&5 * {a}) div &5 = {a}"]
    return R.choice(l)
def divs(num):
    """Problems of divisibility, congruences, coprimality and gcd"""
    v = lambda: R.choice("abcdmnxy")
    o, z = ("1", "0") if num else ("&1", "&0")
    t = lambda: R.choice([v, v, lambda: f"{v()} * {v()}", lambda: f"({v()} + {v()})", lambda: R.choice([o, z]), lambda: f"gcd({v()},{v()})"])()
    atom = lambda: R.choice([lambda: f"{t()} divides {t()}", lambda: f"({t()} == {t()}) (mod {v()})", lambda: f"coprime({v()},{t()})",
                             lambda: f"{v()} = {t()}"])()
    a, b, c, d, n = R.sample("abcdn", 5)
    l = [f"{a} divides {b} /\\ {b} divides {c} ==> {a} divides {c}", f"{a} divides {b} /\\ {a} divides {c} ==> {a} divides ({b} + {c})",
         f"coprime({a},{b}) /\\ {a} divides {b} * {c} ==> {a} divides {c}", f"({a} == {b}) (mod {n}) ==> ({a} * {c} == {b} * {c}) (mod {n})",
         f"coprime({a},{b}) /\\ coprime({a},{c}) ==> coprime({a},{b} * {c})", f"gcd({a},{b}) divides {a}", f"gcd({a},gcd({b},{c})) divides {c}",
         f"coprime({a},{n}) ==> ?x. ({a} * x == {b}) (mod {n})", f"({a} == {b}) (mod {c}) ==> gcd({a},{c}) divides gcd({b},{c})",
         f"{a} divides lcm({a},{b})", f"coprime({a},{b}) /\\ {a} divides {c} /\\ {b} divides {c} ==> {a} * {b} divides {c}",
         f"~(coprime({a},{b})) /\\ coprime({a},{o}) ==> ~({a} = {o})"]
    if R.random() < 0.6: return R.choice(l)
    return f"{atom()} /\\ {atom()} ==> {atom()}" if R.random() < 0.7 else f"{atom()} ==> {atom()}"
def ring(real):
    k = R.randrange(4)
    p, q, r = (poly(1, False) for _ in range(3))
    if k == 0: return f"{p} = {q} ==> {p} * {r} = {q} * {r}"
    if k == 1: return f"{p} * {q} = &0 <=> {p} = &0 \\/ {q} = &0"
    if k == 2: return f"{p} pow 2 = {q} /\\ {p} = {r} ==> {r} pow 2 = {q}"
    return f"{p} = &0 /\\ {q} = &0 ==> {r} = &0"
def field():
    p, q, r = (R.choice(["x", "y", "z", "(x + y)", "(x - &1)", "x pow 2"]) for _ in range(3))
    return R.choice([f"~({p} = &0) ==> {q} / {p} * {p} = {q}", f"~({p} = &0) /\\ ~({r} = &0) ==> {q} / {p} + {q} / {r} = {q} * ({p} + {r}) / ({p} * {r})",
        f"&0 < {p} ==> {p} * inv {p} = &1", f"inv(inv {p}) = {p}", f"{q} / {p} = {q} * inv {p}", f"~({p} = &0) ==> ({q} / {p} = {r} <=> {q} = {r} * {p})",
        f"{q} / {p} * {p} = {q}", f"~({p} = &0) /\\ {q} = {r} / {p} ==> {p} * {q} = {r}", f"inv({p} * {q}) = inv {q} * inv {p}",
        f"&0 < {p} /\\ &0 < {q} ==> inv {p} - inv {q} = ({q} - {p}) / ({p} * {q})"])

conv = lambda c, t: print(f"conv|{c}|{t}")
OPS = [("LE", "<="), ("LT", "<"), ("GE", ">="), ("GT", ">"), ("EQ", "=")] + 3 * [("ADD", "+")] + 2 * [("SUB", "-"), ("MUL", "*")]
for ty, kinds in [("real", 11), ("int", 11), ("num", 5)]:
    print(f'str|prio "{ty}"')
    real = ty == "real"
    for _ in range(N * 2 // 5):
        k = R.randrange(kinds)
        if k == 0:
            print(f"str|smt [] `{R.choice([lambda: true(ty, True), lambda: true(ty, True), lambda: formula(R.randrange(3), ty, True)])()}`")
        elif k < 3 and ty == "num": print(f"thm|ARITH_RULE `{R.choice([lambda: true(ty, True), lambda: formula(R.randrange(3), ty, True)])()}`")
        elif ty == "num":
            if k == 3: print(f"thm|NUMBER_RULE `{divs(True)}`")
            else: conv("NUM_TO_INT_CONV", R.choice(["", "!x y. ", "?x. !y. "]) + formula(1, ty, False))
        elif k < 6:
            pre, lit = ("REAL_RAT", rlit) if real else ("INT", ilit)
            j = R.randrange(8)
            if j < 5:
                c, op = R.choice(OPS + ([("DIV", "/")] * 2 if real else [("DIV", "div"), ("REM", "rem")] * 2))
                a = lit()
                conv(f"{pre}_{c}_CONV", f"({a}) {op} ({a if R.random() < 0.1 else lit()})")
            elif j == 5:
                c, op = R.choice([("NEG", "--"), ("ABS", "abs"), ("SGN", "real_sgn" if real else "int_sgn")] + ([("INV", "inv")] * 2 if real else []))
                conv(f"{pre}_{c}_CONV", f"{op} ({lit()})")
            elif j == 6: conv(f"{pre}_POW_CONV", f"({lit()}) pow {R.choice([0, 1, 2, 3, 7, 12])}")
            else:
                c = R.choice(["max", "min"])
                conv(f"{pre}_{c.upper()}_CONV", f"{c} ({lit()}) ({lit()})")
        elif k == 6: conv(f"{'REAL_RAT' if real else 'INT'}_{R.choice(['REDUCE', 'COMPUTE'])}_CONV", expr(3, real))
        elif k == 7: conv(f"{'REAL' if real else 'INT'}_POLY_CONV", poly(3, real))
        elif k == 8:
            if real: print(f"str|arith `{R.choice([true, lambda ty, dm: formula(R.randrange(3), ty, dm)])(ty, False)}`")
            else: print(f"thm|INT_ARITH `{R.choice([true, lambda ty, dm: formula(R.randrange(3), ty, dm)])(ty, True)}`")
        elif k == 9:
            if R.random() < 0.6: print(f"thm|{'REAL' if real else 'INT'}_RING `{ring(real)}`")
            else:
                p, q, r = (poly(1, False) for _ in range(3))
                c = f"({p}) * ({poly(1, False)}) + ({q}) * ({r})" if R.random() < 0.8 else poly(2, False)
                print(f"str|{'real' if real else 'int'}_cofs [`{p}`; `{q}`] `{c}`")
        elif real: print(f"thm|REAL_FIELD `{field()}`")
        elif R.random() < 0.6: print(f"thm|INTEGER_RULE `{divs(False)}`")
        elif R.random() < 0.5: conv("INT_REM_DOWN_CONV", f"((x rem n + {poly(1, False)} rem n) * (y rem n) pow 2 - ({poly(2, False)}) rem n) rem n")
        else: conv("INT_POW_REM_CONV", f"({ilit()}) pow {R.choice([0, 1, 2, 5, 100, 12345])} rem ({ilit()})")
