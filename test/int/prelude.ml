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
(* REAL_ARITH, with the atoms and the refutation of every case *)
let arith tm =
  let log = ref ([]:string list) in
  let r = try sthm(GEN_REAL_ARITH (fun tr (eq,le,lt) ->
      log := String.concat ", " (map (string_of_term o concl) (eq @ le @ lt)) :: !log;
      REAL_LINEAR_PROVER (fun hs p -> log := cert p :: !log; tr hs p) (eq,le,lt)) tm)
    with Failure m -> "failure " ^ m in
  r ^ " ## " ^ String.concat " ## " (rev (!log));;
let prio s = (match s with "num" -> prioritize_num() | "int" -> prioritize_int()
  | _ -> prioritize_real()); s;;
let cofs l = String.concat " ## " (map string_of_term l);;
let real_cofs tms tm = cofs(real_ideal_cofactors tms tm);;
let int_cofs tms tm = cofs(int_ideal_cofactors tms tm);;
let ideal tms tm = REAL_IDEAL_CONV tms tm;;
let intc t = string_of_bool(is_intconst t) ^ " " ^ string_of_num(dest_intconst t);;
let mkint p = tm(mk_intconst(num p));;
let INT_OF_REAL_C tm = INT_OF_REAL_THM (REAL_ARITH tm);;
let theories() = string_of_int(length(!smt_theories)) ^ " " ^ String.concat " " (!smt_commutative);;
let compute (c:conv) t = c t;;
(* A division by zero raises an exception that is not a Failure: such a case is given up too. *)
let case n f = case n (fun () -> try f() with Division_by_zero -> give_up := true; "");;
