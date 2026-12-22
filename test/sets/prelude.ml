let s3t (a,b,c) = String.concat " ## " (map stmt [a;b;c]);;
let quads (f:term->term list) t = "[" ^ String.concat "; " (map string_of_term (f t)) ^ "]";;
let mks l ty = mk_setenum(l,ty);;
let isse t = string_of_bool(is_setenum t);;
(* SET_RULE with the statistics of the search of SMT *)
let setr tm = with_stats (fun () -> sthm(SET_RULE tm));;
(* The result of an inductive definition of a set, and the definitions known afterwards *)
let indset tm = s3t(new_inductive_set tm) and coindset tm = s3t(new_coinductive_set tm);;
let defs() = string_of_int(length(definitions())) ^ " " ^ string_of_int(length(!the_inductive_definitions));;
let constr s = string_of_type(get_const_type s);;
(* The goals after a tactic *)
let goal1 tm (tac:tactic) = let _ = g tm in let _ = e tac in sgoals(p());;
