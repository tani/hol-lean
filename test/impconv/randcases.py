"""Usage: randcases.py N SEED: random cases of implicational rewriting for test/tactics/gen.py."""
import random, sys
n, seed = int(sys.argv[1]), int(sys.argv[2])
rnd = random.Random(seed)
pick = rnd.choice

def num(d, vs):
    if d == 0 or rnd.random() < 0.25: return pick(vs + ["0", "1", "2"])
    op = pick(["+", "*", "-", "DIV", "DIV", "MOD", "MOD", "SUC", "f"])
    if op == "SUC": return f"(SUC {num(d-1, vs)})"
    if op == "f": return f"(f {num(d-1, vs)})"
    return f"({num(d-1, vs)} {op} {num(d-1, vs)})"
def atom(vs):
    k = rnd.random()
    if k < .55: return f"({num(2, vs)} {pick(['=', '<', '<=', '='])} {num(1, vs)})"
    if k < .65: return f"(P {num(1, vs)})"
    if k < .75: return f"(R {num(1, vs)} {num(1, vs)})"
    if k < .8:
        v = pick("uvxy"); return f"((\\{v}. {num(2, vs + [v])}) = g)"
    return pick(["p", "q", "T", "F", "EVEN " + num(1, vs)]).join("()")
def form(d, vs):
    if d == 0 or rnd.random() < .15: return atom(vs)
    op = pick(["/\\", "/\\", "\\/", "==>", "==>", "==>", "<=>", "~", "!", "?"])
    if op == "~": return f"(~{form(d-1, vs)})"
    if op in "!?":
        v = pick("uvxy"); return f"({op}{v}:num. {form(d-1, vs + [v])})"
    return f"({form(d-1, vs)} {op} {form(d-1, vs)})"

thms = """MOD_LT DIV_LT DIV_REFL DIV_MULT SUB_ADD LT_IMP_LE LT_TRANS LE_TRANS LET_TRANS LE_ANTISYM
EQ_IMP_LE MULT_CLAUSES ADD_CLAUSES ADD_SYM SUB_EQ_0 DIV_EQ_0 MOD_LT_EQ DIV_MONO LE_REFL NOT_LT NOT_LE
RDIV_LT_EQ LE_RDIV_EQ SUC_INJ EXISTS_REFL LT_NZ ADD_SUB SUB_REFL MOD_EQ_0 DIV_LE EVEN_ADD""".split()
hyps = ["!x. P x ==> f x = x", "!x y. R x y ==> P x", "!x. P x ==> ~(x = 0)", "p ==> q /\\ f x = 0",
        "!x. f x = 1", "R x y ==> f y = x", "!x y z. R x y /\\ R y z ==> R x z", "!x. P x ==> !y. R x y",
        "!x y. x = y ==> f x = f y", "!x. ?y. R x y", "~P x", "x = f x"]
for _ in range(n):
    vs = ["x", "y", "z"]
    goal = form(pick([1, 2, 3]), vs)
    if rnd.random() < .3: goal = f"({pick(hyps)}) ==> {goal}"
    used = [] # facts that are discharged and given to the tactic
    def th():
        if rnd.random() < .4:
            used.append(pick(hyps)); return f"th{len(used)}"
        return pick(thms)
    def ths(ns): return "; ".join(th() for _ in range(pick(ns)))
    k = rnd.random()
    if k < .5: tac = f"IMP_REWRITE_TAC[{ths([0, 1, 1, 2, 3])}]"
    elif k < .65: tac = f"SEQ_IMP_REWRITE_TAC[{ths([1, 2, 3])}]"
    elif k < .8: tac = f"CASE_REWRITE_TAC ({th()})"
    elif k < .9: tac = f"TARGET_REWRITE_TAC[{ths([1, 1, 2])}] ({th()})"
    else:
        # an existential goal with a fact that fits
        v = pick("uvxy"); a = atom(vs + [v]); w = num(1, vs)
        goal = f"P ({w}) /\\ {form(1, vs)} ==> {form(1, vs)} \\/ (?{v}. {form(1, vs + [v])} /\\ P {v} /\\ {a})"
        tac = "HINT_EXISTS_TAC"
    pre = "" if used else pick(["", "", "|e (REPEAT STRIP_TAC)", "|e (REPEAT DISCH_TAC)"])
    for i in reversed(range(len(used))):
        goal = f"({used[i]}) ==> {goal}"
    for i in reversed(range(len(used))):
        tac = f"DISCH_THEN (fun th{i+1} -> {tac})"
    print(f"goal|{goal}{pre}|e ({tac})")
