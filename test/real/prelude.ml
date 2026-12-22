let hreal_tybij_1,hreal_tybij_2 = hreal_tybij and real_tybij_1,real_tybij_2 = real_tybij;;
let trat t = string_of_num(rat_of_term t) and tint t = string_of_num(dest_realintconst t);;
let israt t = string_of_bool(is_ratconst t) ^ " " ^ string_of_bool(is_realintconst t);;
let ofrat p q = tm(term_of_rat(div_num (num p) (num q)));;
let ofint p = tm(mk_realintconst(num p));;
let mkint p q = tm(mk_realintconst(div_num (num p) (num q)));;
let compute (c:conv) t = c t;;
(* Refutations *)
let neg_num n = minus_num(num n);;
let rec cert p = match p with
    Axiom_eq n -> "e" ^ string_of_int n
  | Axiom_le n -> "g" ^ string_of_int n
  | Axiom_lt n -> "s" ^ string_of_int n
  | Rational_eq x -> "=" ^ string_of_num x
  | Rational_le x -> ">=" ^ string_of_num x
  | Rational_lt x -> ">" ^ string_of_num x
  | Square t -> "[" ^ string_of_term t ^ "]^2"
  | Eqmul(t,p) -> "[" ^ string_of_term t ^ "]" ^ cert p
  | Sum(p,q) -> "(" ^ cert p ^ " + " ^ cert q ^ ")"
  | Product(p,q) -> "(" ^ cert p ^ " * " ^ cert q ^ ")";;
let log = ref ([]:string list);;
let POLY_NEG_C,POLY_ADD_C,POLY_SUB_C,POLY_MUL_C,POLY_POW_C,POLY_C =
  SEMIRING_NORMALIZERS_CONV REAL_POLY_CLAUSES REAL_POLY_NEG_CLAUSES
   (is_realintconst,REAL_INT_ADD_CONV,REAL_INT_MUL_CONV,REAL_INT_POW_CONV) (<);;
let with_prover prover = GEN_REAL_ARITH
  (mk_realintconst,REAL_INT_EQ_CONV,REAL_INT_GE_CONV,REAL_INT_GT_CONV,
   POLY_C,POLY_NEG_C,POLY_ADD_C,POLY_MUL_C,prover);;
let logged f =
  log := [];
  let r = try f() with Failure m -> "failure " ^ m in
  r ^ " ## " ^ String.concat " ## " (rev (!log));;
(* REAL_ARITH, with the atoms and the refutation of every case *)
let arith tm = logged (fun () -> sthm(with_prover (fun tr (eq,le,lt) ->
  log := String.concat ", " (map (string_of_term o concl) (eq @ le @ lt)) :: !log;
  REAL_LINEAR_PROVER (fun hs p -> log := cert p :: !log; tr hs p) (eq,le,lt)) tm));;
(* A given refutation *)
let refute p tm = logged (fun () -> sthm(with_prover (fun tr hs ->
  tr hs p) tm));;
let sum p q = Sum(p,q) and prod p q = Product(p,q) and emul t p = Eqmul(t,p) and sq t = Square t;;
let eq0 n = Axiom_eq n and ge0 n = Axiom_le n and gt0 n = Axiom_lt n;;
let req n = Rational_eq(num n) and rge n = Rational_le(num n) and rgt n = Rational_lt(num n);;
let rnge n = Rational_le(neg_num n) and rngt n = Rational_lt(neg_num n);;
let hash t = string_of_int(Hashtbl.hash t);;
