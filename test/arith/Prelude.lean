def mes (ths : List (HolM Thm)) (tm : HolM Term) : HolM String := do
  let th ← MESON ths tm
  return (← stmt th) ++ " " ++ toString (← get).inferences
/-- the same with Brand's transformation, and with depth bounds -/
def mesb (ths : List (HolM Thm)) (tm : HolM Term) : HolM String := do
  modify fun st => { st with meson_brand := true }
  let r ← tryCatch (mes ths tm) fun s => return "failure " ++ s
  modify fun st => { st with meson_brand := false }
  return r
def mesd (ths : List (HolM Thm)) (tm : HolM Term) : HolM String := do
  modify fun st => { st with meson_depth := true }
  let r ← tryCatch (mes ths tm) fun s => return "failure " ++ s
  modify fun st => { st with meson_depth := false }
  return r
