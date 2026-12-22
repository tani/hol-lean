"""Usage: randcases.py SEED N: write N random test cases in the format of cases.txt, for higher
order matching, part matching, substitution and the depth conversions."""
import random, sys
R = random.Random(int(sys.argv[1]))
A, B = "A", "bool"
OPS = [("f", [A], A), ("g", [A, A], A), ("P", [A], B), ("Q", [A, A], B), ("/\\", [B, B], B), ("~", [B], B),
       ("=", [A, A], B), ("!", None, B), ("?", None, B), ("h", "fun", A), ("beta", None, None)]
HO = [("F", [A], A), ("G", [A, A], A), ("X", [A], B), ("Y", [A, A], B)]
def term(ty, d, env, ho):
    """A random term; `ho`: with variables of function type as in patterns."""
    if d == 0 or R.random() < 0.15:
        if ty == A: return "(%s:A)" % R.choice(["x", "y", "z"] + env * 2)
        return R.choice(["p", "q", "T"]) + ":bool" if R.random() < 0.3 else \
            "P (%s:A)" % R.choice(["x", "y"] + env * 2)
    if ho and env and R.random() < 0.4:
        n, args, _ = R.choice([o for o in HO if o[2] == ty])
        vs = R.sample(env, min(len(env), len(args)))
        if len(vs) == len(args) and R.random() < 0.8:
            return "(%s:%s->%s) %s" % (n, "->".join(args), ty, " ".join("(%s:A)" % v for v in vs))
        return "(%s:%s->%s) %s" % (n, "->".join(args), ty, " ".join(par(term(a, d - 1, env, ho)) for a in args))
    n, args, res = R.choice([o for o in OPS if o[2] in (ty, None)])
    if n in "!?":
        v = R.choice(["x", "y", "u"])
        return "(%s%s:A. %s)" % (n, v, term(B, d - 1, env + [v], ho))
    if n == "h":
        v = R.choice(["x", "y", "u"])
        return "(h:(A->A)->A) (\\%s:A. %s)" % (v, term(A, d - 1, env + [v], ho))
    if n == "beta":
        v = R.choice(["x", "y", "u"])
        return "(\\%s:A. %s) %s" % (v, par(term(ty, d - 1, env + [v], ho)), par(term(A, d - 1, env, ho)))
    a = [par(term(t, d - 1, env, ho)) for t in args]
    if n in ("/\\", "="): return "%s %s %s" % (a[0], n, a[1])
    if n == "~": return "~" + a[0]
    return "(%s:%s->%s) %s" % (n, "->".join(args), res, " ".join(a))
par = lambda t: "(" + t + ")"
CONVS = ["ONCE_DEPTH_CONV", "DEPTH_CONV", "REDEPTH_CONV", "TOP_DEPTH_CONV", "TOP_SWEEP_CONV"]
def instance(pat):
    """Something that has a chance of matching: replace the names of variables."""
    m = {k: R.choice(["(f:A->A)", "(\\a:A. (g:A->A->A) a (x:A))", "(F:A->A)", "(\\a:A. (y:A))"]) for k in ["(F:A->A)"]}
    m["(G:A->A->A)"] = R.choice(["(g:A->A->A)", "(\\a b:A. (g:A->A->A) b (g a a))", "(\\a b:A. b)"])
    m["(X:A->bool)"] = R.choice(["(P:A->bool)", "(\\a:A. ~(a = (x:A)))", "(\\a:A. p:bool)", "(\\a:A. !u:A. Q a u)"])
    m["(Y:A->A->bool)"] = R.choice(["(Q:A->A->bool)", "(\\a b:A. ~(a = b))", "(\\a b:A. Q b (f a : A))"])
    m["(z:A)"] = R.choice(["(z:A)", "(f x : A)", "(g x z : A)"])
    for k, v in m.items(): pat = pat.replace(k, v)
    return pat
for i in range(int(sys.argv[2])):
    k = R.randrange(6)
    if k <= 2:
        p = "%s:bool" % par(term(B, 4, [], True))
        c = instance(p) if R.random() < 0.85 else "%s:bool" % par(term(B, 4, [], False))
        if k == 0: print("inst|%s|%s" % (p, c)); continue
        if k == 1: print("conv|BRED THENC PART_MATCH lhs (GEN_ALL (REFL `%s`))|%s" % (p, c)); continue
        print("thm|MATCH_MP (GEN_ALL (DISCH `%s` (SPEC_ALL (ASSUME `!r. r /\\ T`)))) (CONV_RULE BRED (ASSUME `%s`))" % (p, c))
    elif k == 3:
        print("conv|%s BETA_CONV|%s:bool" % (R.choice(CONVS), par(term(B, 5, [], False))))
    elif k == 4:
        e = R.choice(["x:A = y", "x:A = (f:A->A) y", "!x:A. f x = x", "!x y:A. g x y = x", "!x:A. P x <=> Q x x",
                      "!x:A. P x <=> q", "!s:A->A. h (\\x:A. s x) = s (z:A)", "u:A = v", "!x:A. ~(P x) <=> P (f x)"])
        print("conv|%s (RWC (ASSUME `%s`))|%s:bool" % (R.choice(CONVS), e, par(term(B, 5, [], False))))
    else:
        l = R.sample(["x:A = y", "y:A = z", "z:A = (f:A->A) x", "f:A->A = \\x. x", "(P:A->bool) = (\\y. Q (x:A) y)", "p <=> q"], R.randint(1, 3))
        print("conv|SUBS_CONV [%s]|%s:bool" % ("; ".join("ASSUME `%s`" % e for e in l), par(term(B, 5, [], False))))
