"""Usage: randcases.py N SEED: random first-order problems, most of them unsatisfiable clauses."""
import random, sys

n, seed = int(sys.argv[1]), int(sys.argv[2])
r = random.Random(seed)
VARS = ["x", "y", "z"]

def term(d, vs, eqs):
    c = r.random()
    if d == 0 or c < 0.5:
        return r.choice(vs * 2 + ["a", "b", "c"])
    if c < 0.8: return f"f({term(d - 1, vs, eqs)})"
    return f"(g ({term(d - 1, vs, eqs)}) ({term(d - 1, vs, eqs)}))"

def atom(vs, eqs):
    c = r.random()
    d = r.choice([0, 1, 1, 2])
    if c < eqs: return f"{term(d, vs, eqs)} = {term(d, vs, eqs)}"
    if c < 0.55: return f"{r.choice('PQ')} ({term(d, vs, eqs)})"
    if c < 0.6: return "p"
    return f"R ({term(d, vs, eqs)}) ({term(d, vs, eqs)})"

def literal(vs, eqs): return r.choice(["~", ""]) + f"({atom(vs, eqs)})"

def clause(eqs):
    vs = VARS[:r.choice([0, 1, 1, 2, 2, 3])]
    body = " \\/ ".join(literal(vs, eqs) for _ in range(r.choice([1, 1, 2, 2, 3])))
    return f"(!{' '.join(vs)}. {body})" if vs else f"({body})"

def formula(d, vs, eqs):
    c = r.random()
    if d == 0 or c < 0.15: return literal(vs, eqs)
    if c < 0.4:
        v = r.choice(VARS)
        return f"({r.choice('!!??') }{v}. {formula(d - 1, vs + [v], eqs)})"
    if c < 0.5: return f"~{formula(d - 1, vs, eqs)}"
    op = r.choice(["/\\", "\\/", "==>", "==>", "<=>"])
    return f"({formula(d - 1, vs, eqs)} {op} {formula(d - 1, vs, eqs)})"

TYPES = "(P:A->bool) = P /\\ (Q:A->bool) = Q /\\ (R:A->A->bool) = R /\\ (f:A->A) = f /\\ (g:A->A->A) = g /\\ (a:A) = a /\\ (b:A) = b /\\ (c:A) = c"
for i in range(n):
    eqs = r.choice([0, 0, 0.15, 0.3])
    if r.random() < 0.7:
        cls = [clause(eqs) for _ in range(r.randint(4, 14))]
        body = " /\\ ".join(cls) + " ==> F"
    else:
        body = formula(4, [], eqs)
        if r.random() < 0.6: body = f"({body}) \\/ {formula(4, [], eqs)}"
    tm = f"{TYPES} ==> ({body})"
    if i % 3 == 0: print(f"str|mproof [] `{tm}`")
    else: print(f"prove|{tm}|METIS_TAC[]")
