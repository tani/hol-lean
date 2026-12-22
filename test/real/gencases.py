"""Usage: gencases.py HOL_LIGHT_DIR SEED N: cases for test/tactics/gen.py.

The statements of the theorems of realax.ml, calc_int.ml and realarith.ml, and N random
calculations and problems of linear arithmetic."""
import random, re, sys

LOWER = r"new_definition|new_recursive_definition|new_basic_type_definition|define_quotient_type|lift_function"
for f in ["realax", "calc_int", "realarith"]:
    source = re.sub(r"\(\*(?!\)).*?\*\)", "", open(f"{sys.argv[1]}/{f}.ml").read(), flags=re.S)
    for names, rhs in re.findall(r"^let ([\w', ]+?) *=\s*(\w*)", source, re.M):
        for name in names.split(","):
            if name in ["hreal_tybij", "real_tybij"]: print(f"str|stmt {name}_1\nstr|stmt {name}_2")
            elif re.fullmatch(LOWER, rhs) or \
                 re.fullmatch(r"[A-Z][\w']*", name) and not re.search(r"_(CONV|TAC'?|PROVER|ARITH)$", name):
                print(f"str|stmt {name}")

R = random.Random(int(sys.argv[2]))
def nat():
    k = R.randrange(12)
    return 0 if k == 0 else 1 if k == 1 else R.getrandbits(200) if k == 2 else \
        (1 << R.randrange(70)) - R.randrange(2) if k == 3 else R.randrange(1000) if k < 7 else R.randrange(12)
def lit():
    n = nat()
    k = R.randrange(40)
    if k == 0: return R.choice(["x", "&n", "-- &0", "-- x", "&(SUC 0)", "&1 / &2"])
    return f"&{n}" if n == 0 or R.random() < 0.55 else f"-- &{n}"
def small(): return R.choice([f"&{R.randrange(9)}", f"-- &{R.randrange(1, 9)}"])
def expr(d):
    if d == 0 or R.random() < 0.15: return small() if R.random() < 0.93 else R.choice("xy")
    a = lambda: expr(d - 1)
    return R.choice([lambda: f"({a()} + {a()})", lambda: f"({a()} - {a()})", lambda: f"({a()} * {a()})",
                     lambda: f"(-- {a()})", lambda: f"(abs ({a()}))", lambda: f"({a()} pow {R.randrange(4)})",
                     lambda: f"(if {a()} {R.choice(['<', '<=', '=', '>', '>='])} {a()} then {a()} else {a()})"])()
def poly(d):
    if d == 0 or R.random() < 0.15: return R.choice(["x", "y", "z", "x", "y", small(), "f x", "&n"])
    a = lambda: poly(d - 1)
    return R.choice([lambda: f"({a()} + {a()})", lambda: f"({a()} - {a()})", lambda: f"({a()} * {a()})",
                     lambda: f"(-- {a()})", lambda: f"({a()} pow {R.randrange(4)})"])()

REL = ["<", "<=", "=", ">", ">="]
ATOMS = [["x", "y", "z"], ["x", "y", "z", "w", "a", "b"], ["x", "y", "x * y", "x pow 2"], ["x", "&n", "&(SUC n)"],
         ["f x", "f y", "x"], ["&m", "&(m + n)", "&n", "&(SUC m)"], ["x", "y", "x1", "x2", "alpha", "beta"]]
def linear(atoms, k=4):
    """A list of coefficients and atoms, with "" for the constant"""
    l = [(R.randrange(-4, 5), a) for a in R.sample(atoms, R.randrange(1, min(k, len(atoms)) + 1))]
    if R.random() < 0.6: l.append((R.randrange(-9, 10), ""))
    return l
def show(l):
    def mono(c, a):
        n = f"&{c}" if c >= 0 else f"-- &{-c}"
        if a == "": return n
        return a if c == 1 else f"-- ({a})" if c == -1 and R.random() < 0.5 else f"{n} * {a}"
    s = ""
    for c, a in l:
        if s and c < 0 and R.random() < 0.6: s = f"{s} - {mono(-c, a)}"
        else: s = f"{s} + {mono(c, a)}" if s else mono(c, a)
    return s or "&0"
def total(ls):
    d = {}
    for k, l in ls:
        for c, a in l: d[a] = d.get(a, 0) + k * c
    return [(c, a) for a, c in d.items() if c]
def entailed():
    """Inequalities and one that follows, or almost"""
    atoms = R.choice(ATOMS)
    hyps, ls = [], []
    strict = False
    for _ in range(R.randrange(1, 6)):
        l, r, op = linear(atoms), linear(atoms), R.choice(REL)
        hyps.append(f"{show(l)} {op} {show(r)}")
        if R.random() < 0.8:
            k = R.randrange(1, 5)
            if op in "=" and R.random() < 0.5: k = -k
            if op[0] == "<": l, r = r, l
            ls += [(k, l), (-k, r)]
            strict = strict or op in "<>"
    slack = R.choice([0, 0, 0, 1, -1])
    concl = show(total(ls + [(slack, [(1, "")])])) + (" > &0" if strict and slack >= 0 else " >= &0")
    s = " /\\ ".join(hyps) + " ==> " + concl
    k = R.randrange(5)
    if k == 0: return f"~({' /\\ '.join(hyps)} /\\ ~({concl}))"
    if k == 1: return " ==> ".join(hyps) + " ==> " + concl
    return s
def aterm(d):
    if d == 0 or R.random() < 0.2: return R.choice(["x", "y", "z", "x", small()])
    a = lambda: aterm(d - 1)
    return R.choice([lambda: f"({a()} + {a()})", lambda: f"({a()} - {a()})", lambda: f"abs({a()})",
                     lambda: f"(max ({a()}) ({a()}))", lambda: f"(min ({a()}) ({a()}))", lambda: f"(&2 * {a()})",
                     lambda: f"(if {a()} <= {a()} then {a()} else {a()})"])()
def formula(d):
    if d == 0: return f"{aterm(1)} {R.choice(REL)} {aterm(1)}"
    a = lambda: formula(d - 1)
    k = R.randrange(9)
    return [lambda: f"({a()} /\\ {a()})", lambda: f"({a()} \\/ {a()})", lambda: f"({a()} ==> {a()})",
            lambda: f"({a()} <=> {a()})", lambda: f"~({a()})", lambda: f"(!x. {a()})", lambda: f"(?x. {a()})",
            lambda: f"(if {a()} then {a()} else {a()})", lambda: "(p \\/ T)"][k]()
TRUE = [lambda a, b, c: f"abs({a} + {b}) <= abs({a}) + abs({b})", lambda a, b, c: f"max ({a}) ({b}) >= {R.choice([a, b])}",
        lambda a, b, c: f"min ({a}) ({b}) + max ({a}) ({b}) = {a} + {b}", lambda a, b, c: f"abs(max ({a}) ({b})) <= max (abs({a})) (abs({b}))",
        lambda a, b, c: f"{a} < {b} /\\ {b} <= {c} ==> {a} < {c}", lambda a, b, c: f"{a} <= {b} \\/ {b} <= {a}",
        lambda a, b, c: f"({a} = {b}) <=> {a} <= {b} /\\ {b} <= {a}", lambda a, b, c: f"min ({a}) (min ({b}) ({c})) <= {c}",
        lambda a, b, c: f"abs({a} - {c}) <= abs({a} - {b}) + abs({b} - {c})", lambda a, b, c: f"~({a} < {b}) <=> {b} <= {a}"]

def conv(c, t): print(f"conv|{c}|{t}")
for _ in range(int(sys.argv[3])):
    k = R.randrange(22)
    if k < 4:
        c, op = R.choice([("LE", "<="), ("LT", "<"), ("GE", ">="), ("GT", ">"), ("EQ", "="), ("ADD", "+"), ("ADD", "+"),
                          ("ADD", "+"), ("SUB", "-"), ("MUL", "*"), ("MUL", "*")])
        a = lit()
        conv(f"REAL_INT_{c}_CONV", f"{a} {op} {a if R.random() < 0.1 else lit()}")
    elif k == 4:
        c, op = R.choice([("NEG", "--"), ("ABS", "abs")])
        conv(f"REAL_INT_{c}_CONV", f"{op} ({lit()})")
    elif k == 5: conv("REAL_INT_POW_CONV", f"({lit()}) pow {R.choice([0, 1, 2, 3, 7, 12])}")
    elif k == 6: conv("REAL_INT_REDUCE_CONV", expr(3))
    elif k == 7: conv("REAL_INT_COMPUTE_CONV", expr(3))
    elif k in (8, 9): conv("POLY_C", poly(3))
    elif k == 10: print(f"str|trat `{lit()} / {lit()}`"); print(f"str|ofrat ({R.randrange(-99, 99)}) {R.randrange(1, 30)}")
    elif k == 11:
        t = f"({R.choice([poly, aterm])(R.randrange(4))}):real" if R.random() < 0.7 else entailed()
        print(f"str|hash `{t.replace('f x', 'f (x:real)')}`") # invented types have other numbers
    elif k < 17: print(f"str|arith `{entailed()}`")
    elif k < 20:
        s = R.choice(TRUE)(*(aterm(R.randrange(2)) for _ in range(3)))
        print(f"str|arith `{s}`")
    else: print(f"str|arith `{formula(R.randrange(4))}`")
