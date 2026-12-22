"""Usage: gencases.py HOL_LIGHT_DIR SEED N: cases for test/tactics/gen.py.

The statements of the theorems of lists.ml, and N random calculations with lists, characters and
strings."""
import random, re, sys

source = re.sub(r"\(\*(?!\)).*?\*\)", "", open(f"{sys.argv[1]}/lists.ml").read(), flags=re.S)
for names in re.findall(r"^let ([\w', ]+?) *=", source, re.M):
    for name in names.split(","):
        if name in ["list_CASES", "list_of_seq", "char_INDUCT", "char_RECURSION"] or \
           re.fullmatch(r"[A-Z][\w']*", name) and not re.search(r"_(CONV|TAC)$", name):
            print(f"str|stmt {name}")

R = random.Random(int(sys.argv[2]))
def num(): return str(R.choice([0, 1, 2, 3, 5, 10, R.randrange(300)]))
def seq(f, k=6): return "[" + "; ".join(f() for _ in range(R.randrange(k))) + "]"
CHARS = "abcxyzABC 019.,;:!?*()[]{}|/<>=+-_~#$%^&@'"
ESCAPES = ["\\n", "\\t", "\\\\", "\\\"", "\\b", "\\r", "\\ ", "\\'"]
def string(k=6):
    """The inside of a string literal in a quotation"""
    return "".join(R.choice(CHARS) if R.random() < 0.85 else
                   R.choice(ESCAPES + [f"\\{R.randrange(256):03d}", f"\\x{R.randrange(256):02X}"])
                   for _ in range(R.randrange(k)))
def similar(s):
    """The same string or one with a small change; escapes stay whole"""
    l = re.findall(r"\\x..|\\\d\d\d|\\.|[^\\]", s)
    k = R.randrange(5)
    if k == 0 or not l: return s
    i = R.randrange(len(l))
    if k == 1: del l[i]
    elif k == 2: l[i] = R.choice(CHARS)
    elif k == 3: l.insert(i, R.choice(CHARS))
    else: l = l[:i] + re.findall(r"\\x..|\\\d\d\d|\\.|[^\\]", string())
    return "".join(l)

def lst(d):
    """A term of type (num)list"""
    if d == 0 or R.random() < 0.2: return R.choice([seq(num, 5), seq(num, 5), "l", "NIL"])
    k = R.randrange(10)
    a = lambda: lst(d - 1)
    return [lambda: f"(CONS {num()} {a()})", lambda: f"(APPEND {a()} {a()})", lambda: f"(REVERSE {a()})",
            lambda: f"(MAP SUC {a()})", lambda: f"(MAP (\\x. x + {num()}) {a()})", lambda: f"(TL {a()})",
            lambda: f"(BUTLAST {a()})", lambda: f"(FILTER (\\x. x < {num()}) {a()})",
            lambda: f"(REPLICATE {R.randrange(4)} {num()})", lambda: f"(MAP2 (+) {a()} {a()})"][k]()
def expr():
    a = lambda: lst(R.randrange(3))
    k = R.randrange(17)
    return [lambda: a(), lambda: f"LENGTH {a()}", lambda: f"HD {a()}", lambda: f"LAST {a()}",
            lambda: f"EL {R.randrange(4)} {a()}", lambda: f"NULL {a()}", lambda: f"ALL (\\x. x < {num()}) {a()}",
            lambda: f"EX EVEN {a()}", lambda: f"MEM {num()} {a()}", lambda: f"ITLIST (+) {a()} {num()}",
            lambda: f"ALL2 (<) {a()} {a()}", lambda: f"ZIP {a()} {a()}", lambda: f"ALLPAIRS (<) {a()} {a()}",
            lambda: f"PAIRWISE (<) {a()}", lambda: f"ASSOC {num()} (ZIP {a()} {a()})", lambda: f"{a()} = {a()}",
            lambda: f"ITLIST2 (\\x y z. x * y + z) {a()} {a()} 0"][k]()
DEFS = "[HD; TL; APPEND; REVERSE; LENGTH; MAP; LAST; BUTLAST; NULL; ALL; EX; ITLIST; MEM; ALL2; MAP2; FILTER; ASSOC; ITLIST2; ZIP; ALLPAIRS; PAIRWISE; NOT_CONS_NIL; CONS_11]"
def conv(c, t): print(f"thm|by_conv ({c}) `{t}`") # the term may have strings with '|' in it
def elem():
    return R.choice([lambda: ("num", num()), lambda: ("num", R.choice("mn")), lambda: ("bool", R.choice(["T", "F", "p /\\ q"])),
                     lambda: ("(num)list", seq(num, 4)), lambda: ("string", '"' + string(4) + '"'), lambda: ("num#bool", f"({num()},T)")])()
def elems(k):
    t, _ = elem()
    l = []
    while len(l) < k:
        u, x = elem()
        if t == u: l.append(x)
    return t, l
def mem():
    """A statement about lists, often true"""
    k = R.randrange(9)
    x, y = R.choice("ab"), R.choice("ab")
    return [lambda: "l = CONS (x:A) m ==> HD l = " + R.choice("xxy") + " /\\ TL l = m",
            lambda: "~NULL (l:(A)list) ==> l = CONS (HD l) (" + R.choice(["TL l", "TL l", "l"]) + ")",
            lambda: "NULL (l:(A)list) /\\ m = l ==> " + R.choice(["m = []", "NULL m", "HD m = x", "~(m = CONS x k)"]),
            lambda: f"[a:A;b] = [c;d] ==> {x} = {R.choice('cd')}",
            lambda: f"~(l = []:(A)list) /\\ HD l = a /\\ TL l = m ==> l = CONS {x} m",
            lambda: f"CONS (a:A) l = CONS b m /\\ f a = g l ==> f {x} = g {R.choice('lm')}",
            lambda: "f (l:(A)list) = [x:B;y] ==> HD(TL(f l)) = " + R.choice("yx"),
            lambda: f"(!l:(A)list. P l <=> NULL l) ==> {R.choice(['P []', '~P [a]', 'P [a]'])}",
            lambda: "TL l = CONS (x:A) m ==> ~NULL(TL l)"][k]()

for _ in range(int(sys.argv[3])):
    k = R.randrange(14)
    if k == 0:
        t, l = elems(R.randrange(12))
        conv(f"LENGTH_CONV", f"LENGTH ([{'; '.join(l)}]:({t})list)")
    elif k == 1:
        t, l = elems(R.randrange(12))
        conv(f"EL_CONV", f"EL {R.randrange(len(l) + 1)} ([{'; '.join(l)}]:({t})list)")
    elif k == 2:
        t, l = elems(R.randrange(12))
        conv(f"REVERSE_CONV", f"REVERSE ([{'; '.join(l)}]:({t})list)")
    elif k == 3:
        f = R.choice(["f", "SUC", "\\n. n", "\\n. n + 1", "\\n. [n;m]", "\\n:num. T", "\\n. f n n", "\\n y. y = n", '\\n:num. "ab"'])
        conv(f"LIST_OF_SEQ_CONV", f"list_of_seq ({f}) {R.randrange(12)}")
    elif k == 4:
        conv(f"LIST_CONV {R.choice(['NUM_ADD_CONV', 'NUM_REDUCE_CONV', '(TRY_CONV NUM_ADD_CONV)', 'REFL'])}",
              seq(lambda: f"{num()} + {num()}" if R.random() < 0.95 else num()))
    elif k in (5, 6):
        s = string(); conv(f"STRING_EQ_CONV", f'"{s}" = "{similar(s)}"')
    elif k == 7:
        a, b = R.randrange(256), R.choice([R.randrange(256), 1 << R.randrange(8), 0])
        bits = lambda c: "ASCII " + " ".join("FT"[c >> i & 1] for i in range(7, -1, -1))
        conv(f"CHAR_EQ_CONV", f"{bits(a)} = {bits(a ^ b)}")
        print(f"str|code `{bits(b)}`")
    elif k == 8:
        s = string(10); print(f'str|tm `"{s}"`'); print(f'str|dstr `"{s}"`')
    elif k == 9: print(f"str|tm `{R.choice(['', 'f ', '~NULL '])}{lst(2)}`")
    elif k in (10, 11): conv(f"REWRITE_CONV{DEFS}", f"{expr()}")
    elif k == 12: conv(f"REWRITE_CONV{DEFS} THENC NUM_REDUCE_CONV", f"{expr()}")
    else: print(f"str|smt [] `{mem()}`")
