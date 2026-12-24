"""Usage: compare.py UPSTREAM LEAN COUNTERPARTS_MD: compare the names bound at toplevel; see README.md."""
import collections, fnmatch, re, sys

counterparts = open(sys.argv[3]).read()
# the Lean modules for each file of upstream
modules = {}
for f, cell in re.findall(r"^\| `(\w+)(?:\.ml)?` \|(.*?)\|", counterparts, re.M):
    modules[f + ".ml"] = [x.replace("/", ".") for x in re.findall(r"`(HOL/[\w/]+)", cell)]
# the names without a counterpart: * `file.ml`: `name`, `pattern*`, ...: reason
excused = collections.defaultdict(list)
section = counterparts.split("## Names without a counterpart", 1)[1].split("\n## ", 1)[0]
for item in re.split(r"^\* ", section, flags=re.M)[1:]:
    f, names, reason = re.match(r"`(\w+\.ml)`:\s*((?:``? ?[^`]+`+[,\s]*)+):\s+(\S.*)", item, re.S).groups()
    excused[f] += re.findall(r"`+ ?([^`]+?) ?`+", names)

theorems, consts, suffix = set(), {}, collections.defaultdict(set)
for line in open(sys.argv[2]):
    kind, name, *mod = line.rstrip("\n").split("\t")
    if not mod: theorems.add(name); continue
    consts[name] = (kind, mod[0])
    suffix[name.split(".")[-1]].add((name, mod[0]))

types = {}
total, missing, order = collections.Counter(), collections.defaultdict(list), []
for line in open(sys.argv[1]):
    f, kind, name, ty = line.rstrip("\n").split("\t")
    if f not in order: order.append(f)
    if kind == "module": continue
    total[f] += 1
    if name.startswith("Hol."): name = name[4:]
    path = name.split(".")
    types[name] = ty.replace("Hol.", "")
    if ty in ("thm", "Hol.thm") and len(path) == 1:
        # a theorem: stored under its name, and a function that fetches it, except for names like _MATCH
        ok = name in theorems and (consts.get("HOL." + name, ("",))[0] == "thm" or name[0] == "_")
    elif len(path) == 1 and "HOL." + name in consts: ok = True
    else:
        # in a namespace of a module for this file, or a field of the state
        ok = any(n == "HOL.HolState." + path[-1] or any(m == x or m.startswith(x + ".") for x in modules.get(f, []))
                 for n, m in suffix[path[-1]])
    if not ok: missing[f].append(name)

bad = False
# Theorems that are not values of upstream's toplevel must have a name with a dot: the others are exported, and
# their names are not free for users.  A pair NAME is stored as NAME_1 and NAME_2.
for n in sorted(theorems):
    pair = re.fullmatch(r"(\w+)_[12]", n)
    if re.fullmatch(r"[\w']+", n) and types.get(n) != "thm" and not (pair and types.get(pair[1]) == "thm * thm"):
        print(f"{n}: stored like a theorem of upstream's toplevel, which has none of this name"); bad = True
for f in order:
    if f not in modules and f != "system.ml": print(f"{f} is not in the table of counterparts.md"); bad = True
    rest = [n for n in missing[f] if not any(fnmatch.fnmatchcase(n, p.replace("[", "[[]")) for p in excused[f])]
    if rest: print(f"{f}: neither in Lean nor explained: {' '.join(rest)}"); bad = True
    stale = [p for p in excused[f] if not any(fnmatch.fnmatchcase(n, p) for n in missing[f])]
    if stale: print(f"{f}: explained, but in Lean or not upstream: {' '.join(stale)}"); bad = True
n, k = sum(total.values()), sum(map(len, missing.values()))
print(f"{len(order)} files, {n} names upstream, {n - k} in Lean, {k} listed in counterparts.md as left out or renamed"
      if not bad else "names differ")
sys.exit(bad)
