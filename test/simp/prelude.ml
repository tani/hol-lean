(* Structure of the statement of a theorem, with all types. *)
let stmt th =
  let sexp l = "(" ^ String.concat " " l ^ ")" in
  let rec pty = function
      Tyvar v -> v
    | Tyapp("bool",[]) -> "bool"
    | Tyapp(c,l) -> sexp (c :: map pty l) in
  let rec ptm = function
      Var(x,ty) -> sexp ["v"; x; pty ty]
    | Const(c,ty) -> sexp ["c"; c; pty ty]
    | Comb(s,t) -> sexp ["@"; ptm s; ptm t]
    | Abs(v,t) -> sexp ["l"; ptm v; ptm t] in
  String.concat " " (map ptm (hyp th @ [concl th]));;
let s3 (a,b,c) = String.concat " ## " (map sthm [a;b;c]);;
let strong_ind tm = let a,b,_ = new_inductive_definition tm in derive_strong_induction(a,b);;
let strong_coind tm = let _,b,c = new_coinductive_definition tm in derive_strong_coinduction(c,b);;
let sths l = String.concat " ## " (map sthm l);;
let mkr b t = sths (mk_rewrites b (ASSUME t) []);;
let simp1 c = GEN_SIMPLIFY_CONV DEPTH_SQCONV (basic_ss []) 3 c;;
let simp2 c = GEN_SIMPLIFY_CONV REDEPTH_SQCONV (basic_ss []) 3 c;;
let simp3 c = GEN_SIMPLIFY_CONV TOP_SWEEP_SQCONV (basic_ss []) 3 c;;
let simpconv t c thl = SIMPLIFY_CONV (ss_of_conv t c empty_ss) thl;;
let simpcong l thl = SIMPLIFY_CONV (ss_of_congs l (basic_ss [])) thl;;
let show_congs() = sths(basic_congs()) and show_rewrites() = sths(basic_rewrites());;
let decls() =
  do_list new_constant ["SS",`:A->A`; "FF",`:A->A`; "GG",`:A->A`; "X0",`:A`; "PP",`:A->bool`; "RR",`:A->A->bool`]; "";;
