let out = open_out (Sys.getenv "ORC_OUT");;
let case n f =
  let r = try "ok: " ^ f() with Failure m -> "error: " ^ m
    | Match_failure _ -> "match failure" | Noparse -> "error: Noparse" in
  Printf.fprintf out "%d\t%s\n%!" n (String.escaped r);;
let sthm = string_of_thm;;
let sinst (a,b,c) =
  let l f x = "[" ^ String.concat "; " (map f x) ^ "]" in
  l (fun (n,t) -> string_of_int n ^ "," ^ string_of_term t) a ^ " " ^
  l (fun (t,x) -> string_of_term t ^ "/" ^ string_of_term x ^ ":" ^ string_of_type (type_of x)) b ^ " " ^
  l (fun (t,x) -> string_of_type t ^ "/" ^ string_of_type x) c;;
let smatch l v c =
  let i = term_match l v c in
  sinst i ^ " " ^ string_of_term (instantiate i v) ^ " " ^ string_of_thm (INSTANTIATE i (REFL v));;
let sgoals = print_to_string pp_print_goalstack;;
let RWC th = PART_MATCH lhs th;;
let ASSUME_CONV tm = if is_eq tm then ASSUME tm else fail();;
let ASSUME_C = ASSUME;;
let REV_CONJ th = end_itlist CONJ (rev (CONJUNCTS th));;
let UNIFY_ACCEPT_TAC (mvs:term list) (th:thm):tactic =
  fun (asl,w) ->
    let insts = term_unify mvs (concl th) w in
    ([],insts),[],
    let th' = INSTANTIATE insts th in
    fun i [] -> INSTANTIATE i th';;
let BRED = REDEPTH_CONV BETA_CONV;;
