import HOL.Library.Export
/- For `HOL/Tests/State.lean`: only a theorem on top of the library. -/
hol_prove SHARED : `!n. n + 0 = 0 + n` by REWRITE_TAC[ADD_CLAUSES]
hol_export SHARED as HOL.Tests.State.shared_c
