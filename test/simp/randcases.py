"""Usage: randcases.py SEED N: write N random test cases in the format of cases.txt, for TAUT,
rewriting and simplification.  The rewrite rules terminate: the symbols of a left hand side
are greater than those of the right hand side in the order f > g > h > constants.  Where
antecedents become rewrite rules (STRICT), formulas have only equations between such
variables, and no equivalences."""
import random, sys
R = random.Random(int(sys.argv[1]))
v = lambda x: "(%s:A)" % x
STRICT = False
par = lambda t: "(" + t + ")"
UN = ["f", "g", "h"]
def tm(d, env, level=3):
    """An individual term with functions from the last `level` ones of UN and the operation m."""
    if d == 0 or R.random() < 0.25: return v(R.choice(env))
    if level == 0: return v(R.choice(env))
    k = R.random()
    if k < 0.7: return "(%s:A->A) %s" % (R.choice(UN[3 - level:]), par(tm(d - 1, env, level)))
    if k < 0.8 and level == 3:
        return "if %s then %s else %s" % (fm(d - 1, env), tm(d - 1, env), tm(d - 1, env))
    if k < 0.85 and level == 3:
        x = R.choice(["x", "y", "u"])
        return "(\\%s:A. %s) %s" % (x, tm(d - 1, env + [x]), par(tm(d - 1, env)))
    return "(m:A->A->A) %s %s" % (par(tm(d - 1, env, level)), par(tm(d - 1, env, level)))
def fm(d, env):
    if d == 0 or R.random() < 0.15:
        k = R.randrange(5)
        if k == 0: return R.choice(["T", "F", "p:bool", "q:bool"])
        if k == 1: return "(R:A->A->bool) %s %s" % (v(R.choice(env)), v(R.choice(env)))
        if k == 2 and STRICT: return "%s = %s" % (v(R.choice(env[2:])), v(R.choice(["a", "b"])))
        if k == 2: return "%s = %s" % (par(tm(1, env)), par(tm(1, env)))
        return "(%s:A->bool) %s" % (R.choice("PQ"), par(tm(1, env)))
    k = R.randrange(12)
    s = lambda: par(fm(d - 1, env))
    if k < 2: return s() + " /\\ " + s()
    if k < 3: return s() + " \\/ " + s()
    if k < 6: return s() + " ==> " + s()
    if k < 7: return s() + (" /\\ " if STRICT else " <=> ") + s()
    if k < 8: return "~" + s()
    if k < 9: return "if %s then %s else %s" % (s(), s(), s())
    x = R.choice(["x", "y", "u"])
    return "%s%s:A. %s" % (R.choice("!?"), x, fm(d - 1, env + [x]))
def rule():
    k = R.randrange(17)
    if k < 4:
        l = R.randrange(3); a = R.choice(["x", "x", "a", "y"])
        lhs = "(%s:A->A) %s" % (UN[l], par(v(a) if R.random() < 0.7 else "(h:A->A) " + v(a)))
        eq = "%s = %s" % (lhs, par(tm(2, ["a", "b", a], 2 - l)))
        if R.random() < 0.6: eq = "%s ==> %s" % (fm(R.randrange(2), ["a", a, a, "z"]), eq)
        return R.choice(["!x:A. ", "!x y z:A. ", ""]) + eq
    if k == 16: return "!s:A->A. (!x. P x ==> s x = b) ==> (m:A->A->A) (s a) (s b) = c"
    return R.choice(["!x y:A. m x y = m y x : A", "(a:A) = b", "!x:A. P x ==> Q x", "!x:A. ~(P x)", "~(a:A = b)",
        "(P:A->bool) a", "(P:A->bool) x", "!x:A. Q x", "(R:A->A->bool) a b", "!x y z:A. R x y /\\ R y z ==> R x z",
        "!x:A. (?y. R x y) ==> P x", "!x y:A. R x y ==> f x = (b:A)", "!x y:A. R x y <=> x = y",
        "!x:A. m x x = (x:A)", "!x:A. P x <=> Q x /\\ q", "!x y:A. Q x ==> m x y = m y (x:A) : A", "p ==> !x:A. P x",
        "(x:A) = c", "(R:A->A->bool) x y", "p:bool"])
def prop(d):
    if d == 0 or R.random() < 0.1: return R.choice(["p", "q", "r", "s"]) + ":bool"
    k = R.randrange(7)
    s = lambda: par(prop(d - 1))
    if k == 0: return "~" + s()
    if k == 1: return "if %s then %s else %s" % (s(), s(), s())
    return s() + " " + R.choice(["/\\", "\\/", "==>", "==>", "<=>"]) + " " + s()
STD = ["CONJ_ACI", "DE_MORGAN_THM", "NOT_FORALL_THM", "NOT_EXISTS_THM", "FUN_EQ_THM", "RIGHT_IMP_FORALL_THM",
       "LEFT_IMP_EXISTS_THM", "NOT_IMP", "COND_EXPAND", "IMP_IMP", "DISJ_ACI", "FORALL_AND_THM", "COND_RAND",
       "UNWIND_THM2", "FORALL_UNWIND_THM2", "EQ_SYM_EQ", "IMP_CONJ_ALT"]
CONVS = ["REWRITE_CONV", "PURE_REWRITE_CONV", "ONCE_REWRITE_CONV", "PURE_ONCE_REWRITE_CONV", "SIMP_CONV", "SIMP_CONV",
         "SIMP_CONV", "PURE_SIMP_CONV", "ONCE_SIMP_CONV", "simp1", "simp2", "simp3"]
for i in range(int(sys.argv[2])):
    k = R.randrange(8)
    if k == 0:
        p = prop(3)
        if R.random() < 0.6: p = R.choice(["%s \\/ ~%s", "%s ==> %s", "(%s ==> p) ==> (~%s ==> p) ==> p"]) % (par(p), par(p))
        print("thm|TAUT `%s`" % p)
    elif k == 1:
        a, b = R.choice([("IMP_CONJ_ALT", "x"), ("CONJ_ACI", "x")]), prop(3)
        print("conv|%s [%s]|%s" % (R.choice(CONVS), R.choice(STD[:6] + STD[7:11]), par(b)))
    elif k == 2:
        STRICT = True
        print("goal|%s ==> %s|e (REPEAT STRIP_TAC)|e (%s [%s])" % (par(rule()), par(fm(3, ["a", "b", "x"])),
            R.choice(["ASM_REWRITE_TAC", "ASM_SIMP_TAC", "ONCE_ASM_REWRITE_TAC", "PURE_ASM_REWRITE_TAC"]), R.choice(["", "DE_MORGAN_THM"])))
    else:
        rs = ["ASSUME `%s:bool`" % par(rule()) for _ in range(R.randrange(5))]
        if R.random() < 0.25: rs.append(R.choice(STD[:15]))
        c = R.choice(CONVS)
        STRICT = "SIMP" in c or "simp" in c
        print("conv|%s [%s]|%s" % (c, "; ".join(rs), par(fm(4, ["a", "b", "x", "y"])) + ":bool"))
