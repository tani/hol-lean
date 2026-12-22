(* A definition, as a statement with all types, and printed *)
let both th = sthm th ^ " # " ^ stmt th;;
let defn tm = both(define tm);;
(* The theorem that a function exists, with the hypotheses that remain *)
let defn1 tm = both(instantiate_casewise_recursion tm);;
let defn2 tm = both(pure_prove_recursive_function_exists tm);;
let defn3 tm = both(prove_general_recursive_function_exists tm);;
let ndefs() = string_of_int(length(!the_definitions)) ^ " " ^ stmt(hd(!the_definitions));;
let raw_type s = let a,b = define_type s in stmt a ^ " ## " ^ stmt b;;
