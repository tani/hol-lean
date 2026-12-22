import HOL.Library.Export
/- For `HOL/Tests/State.lean`: declarations and theorems on top of the library. -/
hol_define TWICE_DEF : `twice n = n + n`
hol_do parse_as_infix ("<+>", (16, "right"))
hol_define OPLUS : `m <+> n = twice m + n`
hol_prove TWICE_ADD : `!m n. twice (m + n) = twice m + twice n` by
  REWRITE_TAC[TWICE_DEF; ADD_AC]
