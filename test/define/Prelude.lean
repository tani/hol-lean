def both (th : HolM Thm) : HolM String := do
  let th ← th
  return (← sthm th) ++ " # " ++ (← stmt th)
def defn (tm : HolM Term) : HolM String := both (define tm)
def defn1 (tm : HolM Term) : HolM String := both (instantiate_casewise_recursion tm)
def defn2 (tm : HolM Term) : HolM String := both (pure_prove_recursive_function_exists tm)
def defn3 (tm : HolM Term) : HolM String := both (prove_general_recursive_function_exists tm)
def ndefs : HolM String := do
  let l := (← get).the_pair_definitions
  return toString l.length ++ " " ++ (← stmt (← HOL.hd l))
def raw_type (s : String) : HolM String := do
  let (a, b) ← define_type s
  return (← stmt a) ++ " ## " ++ (← stmt b)
