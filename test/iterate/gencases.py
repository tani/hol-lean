"""Usage: gencases.py HOL_LIGHT_DIR SEED N: cases for test/tactics/gen.py.

The statements of the theorems of iterate.ml; N terms from the libraries of HOL Light, and about 3N
random cases: NUMSEG_CONV, EXPAND_NSUM_CONV and EXPAND_SUM_CONV, reading, printing and rewriting of sums."""
import glob, random, re, sys

def source(path):
    return re.sub(r"\(\*(?!\)).*?\*\)", " ", open(path, errors="replace").read(), flags=re.S)
R = random.Random(int(sys.argv[2]))
N = int(sys.argv[3])

NOT_THM = re.compile(r"NUMSEG_CONV|EXPAND_N?SUM_CONV|th")
s = source(f"{sys.argv[1]}/iterate.ml")
for names in re.findall(r"^let ([\w', ]+?) *=", s, re.M):
    for name in names.split(","):
        if not NOT_THM.fullmatch(name.strip()): print(f"str|stmt {name.strip()}")
# theorems with a short proof by automatic tactics, for SMT with statistics
for ths, tm in re.findall(r"\b(?:MESON|SMT)\s*\[([\w; \n]*)\]\s*`([^`]*)`", s):
    print(f"str|smt [{' '.join(ths.split())}] `{' '.join(tm.split())}`")
for tm in re.findall(r"\bARITH_RULE\s*`([^`]*)`", s): print(f"thm|ARITH_RULE `{' '.join(tm.split())}`")
for tm in re.findall(r"\bSET_RULE\s*`([^`]*)`", s): print(f"str|setr `{' '.join(tm.split())}`")

# --- terms from the libraries, read and printed
terms = {}
for path in sorted(sum([glob.glob(f"{sys.argv[1]}/{d}/*.ml") for d in ["Library", "100", "Examples", "Multivariate"]], [])) + \
            [f"{sys.argv[1]}/iterate.ml", f"{sys.argv[1]}/cart.ml"]:
    for tm in re.findall(r"`([^`]*)`", source(path)):
        # operators that are defined in the libraries only are left out
        if re.search(r"\.\.|\bn?sum\b|\biterate\b|polynomial_function|monoidal|\bi?n?product\b", tm) and \
           not re.search(r"\^|\$|\blambda\b|--->|%|complex|Cx|\\\"|\bdot\b|\bnorm\b|_c\b|\bvec\b|\{\}", tm) and len(tm) < 600:
            terms[" ".join(tm.split())] = None
for tm in R.sample(list(terms), min(N, len(terms))): print(f"str|tm `{tm}`")

# --- random sums
def num(d, vs):
    k = R.randrange(9 if d > 0 else 4)
    if k == 0 or not vs and k < 4: return str(R.randrange(12))
    if k < 4: return R.choice(vs + ["n"])
    a, b = num(d - 1, vs), num(d - 1, vs)
    if k == 8: return nsum(d - 1, vs)
    return [f"({a} + {b})", f"({a} * {b})", f"(SUC {a})", f"(if {a} <= {b} then {b} else {a})"][k - 4]
def real(d, vs):
    k = R.randrange(9 if d > 0 else 4)
    if k == 0: return f"&{R.randrange(12)}"
    if k == 1: return R.choice(["x", "y", "--x", "(a:num->real) " + R.choice(vs + ["n"])])
    if k < 4: return f"&{R.choice(vs + ['n'])}"
    a, b = real(d - 1, vs), real(d - 1, vs)
    if k == 8: return rsum(d - 1, vs)
    return [f"({a} + {b})", f"({a} * {b})", f"({a} - {b})", f"({a} pow {R.choice(vs + ['2'])})"][k - 4]
def seg(vs):
    m = R.randrange(8)
    k = R.randrange(12)
    if k == 0: return f"{m}..n"
    if k == 1 and vs: return f"{R.choice(vs)}..{m}"
    if k == 2: return f"SUC {m}..{m + 2}"
    return f"{m}..{max(0, m + R.randrange(-2, 7))}"
def fun(f, vs, d):
    v = R.choice("ijk")
    return f"(\\{v}. {f(d, vs + [v])})"
def nsum(d, vs):
    return f"nsum ({seg(vs)}) " + (fun(num, vs, d) if R.random() < 0.8 else R.choice(["f", "SUC", "(\\i. i)", "(\\i. f)"]))
def rsum(d, vs):
    return f"sum ({seg(vs)}) " + (fun(real, vs, d) if R.random() < 0.8 else R.choice(["a", "(&)", "(\\i. &1)", "(\\i. a)"]))
REWR = {"nsum": "[NSUM_CLAUSES_NUMSEG; NSUM_LMUL; NSUM_ADD_NUMSEG; NSUM_CONST_NUMSEG; NSUM_0; ARITH; ADD_SUB]",
        "sum": "[SUM_CLAUSES_NUMSEG; SUM_LMUL; SUM_RMUL; SUM_ADD_NUMSEG; SUM_SUB_NUMSEG; SUM_CONST_NUMSEG; SUM_0; ARITH; ADD_SUB]"}
for _ in range(N):
    k = R.randrange(10)
    if k < 2: print(f"thm|by_conv (NUMSEG_CONV) `{seg([])}`")
    elif k < 6: print(f"thm|by_conv (EXPAND_NSUM_CONV) `{nsum(R.randrange(3), [])}`")
    else: print(f"thm|by_conv (EXPAND_SUM_CONV) `{rsum(R.randrange(3), [])}`")
for _ in range(N // 2):
    print(f"thm|by_conv (DEPTH_CONV NUM_RED_CONV THENC ONCE_DEPTH_CONV EXPAND_NSUM_CONV THENC NUM_REDUCE_CONV) `{nsum(2, [])}`")
    print(f"thm|by_conv (ONCE_DEPTH_CONV EXPAND_SUM_CONV THENC REAL_RAT_REDUCE_CONV) `{rsum(2, [])}`")
    for k, f in [("nsum", nsum), ("sum", rsum)]:
        c = R.choice(["REWRITE_CONV", "SIMP_CONV", "SIMP_CONV"])
        ths = REWR[k] if R.random() < 0.6 else "[COND_CLAUSES; LE_0; REAL_MUL_LZERO; ARITH_RULE `i <= 5 ==> i < 6`]"
        print(f"thm|by_conv ({c}{ths}) `{f(2, [])}`")
    print(f"str|tm `{R.choice([nsum, rsum])(2, [])} = {R.choice(['x', 'n', '3', '&2'])}`")
