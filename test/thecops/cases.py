"""Usage: cases.py CASES RANDCASES N SEED: the hand written cases, and N random problems of test/metis.

A line `both|TM|THMS` stands for four cases: LEANCOP_TAC and NANOCOP_TAC, each without messages
and with a comparison of all messages of the search."""
import re, subprocess, sys

def both(tm, ths):
    for t in ["LEANCOP_TAC", "NANOCOP_TAC"]:
        print(f"prove|{tm}|{t}[{ths}]")
        print(f"str|trace ({t}[{ths}]) `{tm}`")

for line in open(sys.argv[1]):
    if line.startswith("both|"):
        both(*line.rstrip("\n")[5:].rsplit("|", 1))
    else: print(line, end="")
out = subprocess.run([sys.executable, *sys.argv[2:5]], capture_output=True, text=True, check=True).stdout
for i, line in enumerate(out.splitlines()):
    m = re.fullmatch(r"str\|mproof \[\] `(.*)`|prove\|(.*)\|METIS_TAC\[\]", line)
    # with types, since the width of the numbers of invented types changes the line breaks
    tm = re.sub(r"([!?])((?:[xyz] ?)+)\.", lambda q: q[1] + " ".join(v + ":A" for v in q[2].split()) + ".",
      m[1] or m[2])
    for t in ["LEANCOP_TAC", "NANOCOP_TAC"]:
        print(f"prove|{tm}|{t}[]" if i % 4 == 0 else f"str|trace ({t}[]) `{tm}`")
