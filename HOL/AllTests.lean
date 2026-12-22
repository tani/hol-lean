import HOL.Kernel.Tests
import HOL.Tests.Nonvacuous
import HOL.Tests.ExportRules
import HOL.Tests.Export
import HOL.Tests.Export2
import HOL.Tests.ExportLibrary
import HOL.Tests.ExportReflect
import HOL.Tests.Syntax
import HOL.Tests.Tactics
import HOL.Tests.Simp
import HOL.Tests.Arith
import HOL.Tests.Metis
import HOL.Tests.Thecops
import HOL.Tests.Impconv
import HOL.Tests.Smt
import HOL.Tests.Calc
import HOL.Tests.IndTypes
import HOL.Tests.Lists
import HOL.Tests.Real
import HOL.Tests.Int
import HOL.Tests.Sets
import HOL.Tests.Iterate
import HOL.Tests.Define
import HOL.Audit
/-
All tests, except for those that extend the state of HOL Light in ways that exclude each other:
`HOL/Tests/Frontend.lean`, `HOL/Tests/HolLight.lean`, `HOL/Tests/State.lean` and
`HOL/Tests/State2.lean` are targets of their own in `lakefile.toml`.
-/
