import HOL.Library.Core
import HOL.Proof.Lib
import HOL.Frontend.Commands
/- Print the names of all stored theorems, and of all definitions in modules of `HOL`, with the module. -/
open Lean Meta
run_meta do
  let env ← getEnv
  let st ← HOL.Frontend.getHol
  let mut out := #[]
  for (n, _) in st.theorems do out := out.push s!"thm\t{n}"
  let consts := env.constants.fold (init := #[]) fun l n (c : ConstantInfo) =>
    if n.isInternal || n.isInternalDetail then l else l.push (n, c)
  for (n, c) in consts do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i]!
    if m.getRoot == `HOL then
      let ty := match c.type with
        | .app (.const ``HOL.HolM _) (.const ``HOL.Thm _) => "thm"
        | _ => "def"
      out := out.push s!"{ty}\t{privateToUserName n |>.toString (escape := false)}\t{m}"
  IO.FS.writeFile "NAMES_FILE" ("\n".intercalate out.toList ++ "\n")
