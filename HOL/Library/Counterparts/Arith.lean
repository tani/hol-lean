import HOL.Library.Export.Common
import HOL.Mathlib.Numbers

-- Replay the definitions before proving the public well-foundedness conversions.
set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "sum"

namespace HOL.Export

/-- `tag% "HD"` is `(72, 68)`: the codes of the characters of a name, by which `new_specification`
makes each constant different. -/
elab "tag% " s:str : term => do
  let l := s.getString.toUTF8.toList.map (·.toNat)
  let l := l.map fun n => (Lean.mkNatLit n, Lean.mkConst ``Nat)
  let r := l.dropLast.foldr (init := l.getLast!) fun (n, t) (e, u) =>
    (Lean.mkApp4 (.const ``Prod.mk [0, 0]) t u n e, Lean.mkApp2 (.const ``Prod [0, 0]) t u)
  return r.1

end HOL.Export
