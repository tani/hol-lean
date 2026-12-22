import HOL.Library.Export
/- For `HOL/Tests/State.lean`: a theorem with a name that `HOL/Tests/State/C.lean` uses too.
The Lean names differ, so that the modules can be imported together. -/
namespace HOL.Tests.State.E
hol_prove SHARED : `!p. p ==> p` by REWRITE_TAC[]
end HOL.Tests.State.E
