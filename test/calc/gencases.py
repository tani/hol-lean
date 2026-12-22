"""Usage: gencases.py HOL_LIGHT_DIR SEED N: cases for test/tactics/gen.py.

The statements of the theorems of wf.ml, calc_num.ml, normalizer.ml and grobner.ml, and N random
calculations with numerals, polynomials and systems of equations."""
import random, re, sys

def source(f):
    # comments do not nest here; "(*" also begins the operator "( * )" written "(*)"
    return re.sub(r"\(\*(?!\)).*?\*\)", "", open(f"{sys.argv[1]}/{f}.ml").read(), flags=re.S)

for f in ["wf", "calc_num", "normalizer", "grobner"]:
    for names in re.findall(r"^let ([\w', ]+?|\([\w', ]+\)) *=", source(f), re.M):
        for name in names.strip("()").split(","):
            name = name.strip()
            if not re.fullmatch(r"[A-Z][\w']*", name): continue
            if re.search(r"(_|^)(CONV'?|TAC|RULE|RING)$|^DENUMERAL$", name): continue
            print(f"str|stmt {name}")

R = random.Random(int(sys.argv[2]))
def number(bits):
    """A number of up to so many bits, at times with long runs of zeros or ones."""
    k = R.randrange(bits + 1)
    n = R.getrandbits(k) if k else 0
    for _ in range(R.choice([0, 0, 1, 2, 4])):
        i, j = sorted(R.randrange(k + 1) for _ in range(2))
        run = (1 << j) - (1 << i)
        n = n | run if R.random() < 0.6 else n & ~run
    return n
BIN = [("NUM_ADD_CONV", "+"), ("NUM_MULT_CONV", "*"), ("NUM_SUB_CONV", "-"), ("NUM_DIV_CONV", "DIV"), ("NUM_MOD_CONV", "MOD"),
       ("NUM_LT_CONV", "<"), ("NUM_LE_CONV", "<="), ("NUM_GT_CONV", ">"), ("NUM_GE_CONV", ">="), ("NUM_EQ_CONV", "=")]
UN = [("NUM_SUC_CONV", "SUC"), ("NUM_PRE_CONV", "PRE"), ("NUM_EVEN_CONV", "EVEN"), ("NUM_ODD_CONV", "ODD")]

def expr(d):
    """An arithmetic expression of small numerals"""
    if d == 0 or R.random() < 0.15: return str(R.choice([0, 1, 2, 3, 5, 10, number(20)]))
    k = R.randrange(12)
    if k == 0: return f"({expr(d - 1)}) EXP {R.randrange(5)}"
    if k == 1: return f"SUC({expr(d - 1)})"
    if k == 2: return f"PRE({expr(d - 1)})"
    if k == 3: return f"{R.choice(['MAX', 'MIN'])} ({expr(d - 1)}) ({expr(d - 1)})"
    if k == 4: return f"(if {cond(d - 1)} then {expr(d - 1)} else {expr(d - 1)})"
    if k == 5: return f"FACT {R.randrange(8)}"
    return f"({expr(d - 1)} {R.choice(['+', '+', '*', '-', 'DIV', 'MOD'])} {expr(d - 1)})"
def cond(d):
    k = R.randrange(8)
    if k == 0 and d > 0: return f"({cond(d - 1)} {R.choice(['/\\', '==>'])} {cond(d - 1)})"
    if k == 1: return f"{R.choice(['EVEN', 'ODD'])}({expr(d)})"
    return f"{expr(d)} {R.choice(['<', '<=', '=', '>', '>='])} {expr(d)}"

def poly(d, vs="xyz"):
    if d == 0 or R.random() < 0.1: return R.choice(list(vs) * 2 + [str(R.randrange(4)), str(number(12))])
    k = R.randrange(8)
    if k <= 1: return f"({poly(d - 1, vs)}) EXP {R.randrange(4)}"
    if k == 2: return f"SUC({poly(d - 1, vs)})" if R.random() < 0.2 else f"f({poly(d - 1, vs)})"
    return f"({poly(d - 1, vs)} {R.choice('+*')} {poly(d - 1, vs)})"

def lin(vs, consts):
    return " + ".join([f"{R.randrange(1, 4)} * {v}" for v in R.sample(vs, R.randrange(1, len(vs) + 1))] +
                      ([str(R.randrange(5))] if consts else []))
def system():
    """Hypotheses, and a conclusion that often follows"""
    k = R.randrange(4)
    if k == 0: # linear
        hyps = [(lin("xyz", True), lin("xyz", True)) for _ in range(R.randrange(1, 4))]
        cs = [R.randrange(4) for _ in hyps]
        l = " + ".join(f"{c} * ({a})" for c, (a, _) in zip(cs, hyps))
        r = " + ".join(f"{c} * ({b})" for c, (_, b) in zip(cs, hyps))
        if R.random() < 0.15: l += " + 1"
    elif k == 1: # an element of the ideal
        hyps = [(poly(1, "xy"), poly(1, "xy")) for _ in range(R.randrange(1, 3))]
        cs = [poly(1, "xy") for _ in hyps]
        l = " + ".join(f"({c}) * ({a})" for c, (a, _) in zip(cs, hyps))
        r = " + ".join(f"({c}) * ({b})" for c, (_, b) in zip(cs, hyps))
    elif k == 2: # an element of the radical
        a, b, n = lin("xy", False), lin("xy", True), R.randrange(2, 4)
        return f"({a}) EXP {n} = 0 ==> {R.choice('xy')} * ({a}) = 0" if R.random() < 0.5 else \
               f"x * ({a}) = x * ({b}) /\\ ~(x = 0) ==> {a} = {b}"
    else: # cases
        p, q, r = (lin("xy", True) for _ in range(3))
        return R.choice([f"({p} = {q} <=> {p} + {r} = {q} + {r})", f"(x + {r}) * ({p}) = (x + {r}) * ({q}) ==> x + {r} = 0 \\/ {p} = {q}",
                         f"({p} = {q} \\/ {q} = {r}) ==> ({p}) * ({q}) + ({q}) * ({r}) = ({q}) * ({q}) + ({p}) * ({r})",
                         f"x = {R.randrange(9)} DIV 2 /\\ y = x - 1 ==> x + y = y + x", f"~({p} = {q}) ==> ~({q} = {p})"])
    return " /\\ ".join(f"{a} = {b}" for a, b in hyps) + f" ==> {l} = {r}"

for i in range(int(sys.argv[3])):
    k = R.randrange(12)
    if k <= 2:
        c, op = R.choice(BIN); b = R.choice([8, 40, 200, 700])
        m = number(b); n = R.choice([m, m + 1, abs(m - R.randrange(9))]) if R.random() < 0.15 else number(b)
        print(f"conv|{c}|{m} {op} {n}")
    elif k == 3: c, op = R.choice(UN); print(f"conv|{c}|{op} {number(R.choice([4, 60]))}")
    elif k == 4: print(f"conv|NUM_EXP_CONV|{number(R.choice([3, 20]))} EXP {number(5)}")
    elif k == 5: print(f"conv|EXP_MOD_CONV|({number(20)} EXP {number(R.choice([3, 25]))}) MOD {number(20) + 1}")
    elif k == 6: print(f"conv|{R.choice(['NUM_REDUCE_CONV', 'NUM_REDUCE_CONV', 'NUM_COMPUTE_CONV'])}|{cond(3)}")
    elif k == 7: print(f"conv|NUM_NORMALIZE_CONV|{poly(R.randrange(1, 5))}")
    elif k == 8: print(f"conv|NUM_SIMPLIFY_CONV|{R.choice(['!x. ', '?x. ', ''])}({cond(1)}) \\/ x - {expr(1)} = PRE y /\\ {R.choice(['EVEN', '~ODD'])} (x {R.choice(['DIV', 'MOD'])} {R.choice('yz2')})")
    else: print(f"str|ring `{system()}`")
