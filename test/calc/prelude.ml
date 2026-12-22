#directory "+unix";;
#load "unix.cma";;
(* Cases that take too long are given up; the exception is not a Failure, so it is not caught. *)
exception Timeout;;
let give_up = ref false;;
unset_jrh_lexer;;
let timer t = ignore(Unix.setitimer Unix.ITIMER_REAL {Unix.it_interval = 0.; it_value = t});;
set_jrh_lexer;;
Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ ->
  give_up := true; timer 0.5; raise Timeout));;
let case n f =
  give_up := false; timer 5.;
  let r = try "ok: " ^ f() with Failure m -> "error: " ^ m | Timeout -> "" in
  timer 0.;
  Printf.fprintf out "%d\t%s\n%!" n (if !give_up then "timeout" else String.escaped r);;
(* Run a function with the output of the formatter going to a buffer; the numbers of basis *)
(* elements and critical pairs reported by grobner.ml are added to the result.             *)
let with_counts f =
  let buf = Buffer.create 1000 in
  let fs = Format.pp_get_formatter_out_functions Format.std_formatter () in
  Format.print_flush();
  Format.pp_set_formatter_out_functions Format.std_formatter
    {fs with out_string = Buffer.add_substring buf; out_flush = (fun () -> ());
             out_newline = (fun () -> Buffer.add_char buf '\n')};
  let restore() = Format.print_flush();
    Format.pp_set_formatter_out_functions Format.std_formatter fs in
  let counts() =
    let line l =
      let ws = String.split_on_char ' ' l in
      if mem "critical" ws then
        [String.concat "," (List.filter (fun w -> w <> "" && w.[0] >= '0' && w.[0] <= '9') ws)]
      else [] in
    " [" ^ String.concat " " (List.concat_map line
      (String.split_on_char '\n' (Buffer.contents buf))) ^ "]" in
  let r = try let s = f() in restore(); s ^ counts()
          with Failure m -> restore(); "failure " ^ m ^ counts()
             | Timeout -> restore(); raise Timeout in r;;
let ring tm = with_counts (fun () -> sthm(NUM_RING tm));;
let smt ths tm = sthm(SMT ths tm);;
let tms l = String.concat " ## " (map string_of_term l);;
let NUM_IDEAL = ideal_cofactors
  (let nop = mk_var("nop",bool_ty) in
   dest_numeral,mk_numeral,NUM_EQ_CONV,nop,`(+):num->num->num`,nop,nop,`( * ):num->num->num`,nop,
   `(EXP):num->num->num`,
   prove(`(!x. 0 * x = 0) /\ (!x y z. (x + y = x + z) <=> (y = z)) /\
          (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
     REWRITE_TAC[MULT_CLAUSES; EQ_ADD_LCANCEL] THEN CONV_TAC NUM_RING),TRUTH,NUM_NORMALIZE_CONV);;
(* The normalizer with another order of variables; it returns six conversions *)
let normalizers =
  let sth = prove
   (`(!x y z. x + (y + z) = (x + y) + z) /\ (!x y. x + y = y + x) /\ (!x. 0 + x = x) /\
     (!x y z. x * (y * z) = (x * y) * z) /\ (!x y. x * y = y * x) /\ (!x. 1 * x = x) /\
     (!x. 0 * x = 0) /\ (!x y z. x * (y + z) = x * y + x * z) /\ (!x. x EXP 0 = 1) /\
     (!x n. x EXP (SUC n) = x * x EXP n)`,
    REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES; LEFT_ADD_DISTRIB] THEN
    REWRITE_TAC[ADD_AC; MULT_AC]) in
  SEMIRING_NORMALIZERS_CONV sth TRUTH
    (is_numeral,NUM_ADD_CONV,NUM_MULT_CONV,NUM_EXP_CONV) (fun s t -> t < s);;
let NEG_C,ADD_C,SUB_C,MUL_C,POW_C,POLY_C = normalizers;;
(* The field with two elements, to test the parts for rings and fields *)
let XR = new_definition `XR p q <=> ~(p <=> q)`;;
let XNEG = new_definition `XNEG p <=> (p:bool)`;;
let XINV = new_definition `XINV p <=> (p:bool)`;;
let XMUL = new_definition `XMUL p q <=> p /\ q`;;
let XPOW = new_recursive_definition num_RECURSION
  `(XPOW p 0 <=> T) /\ (!n. XPOW p (SUC n) <=> XMUL p (XPOW p n))`;;
let XSUB = new_definition `XSUB p q <=> XR p q`;;
let XDIV = new_definition `XDIV p q <=> XMUL p (XINV q)`;;
let bdest tm = if tm = `T` then num_1 else if tm = `F` then num_0 else failwith "bdest";;
let bmk x = if not(is_integer_num x) then failwith "bmk" else
  if mod_num x (num 2) =/ num_0 then `F` else `T`;;
let BOOL_CONV = REWRITE_CONV[XR;XNEG;XINV;XMUL;XPOW;XSUB;XDIV]
and BOOL_POW_CONV = RAND_CONV(TOP_DEPTH_CONV num_CONV) THENC REWRITE_CONV[XMUL;XPOW];;
let BNEG_C,BADD_C,BSUB_C,BMUL_C,BPOW_C,BPOLY_C =
  let sth = prove
   (`(!x y z. XR x (XR y z) = XR (XR x y) z) /\ (!x y. XR x y = XR y x) /\ (!x. XR F x = x) /\
     (!x y z. XMUL x (XMUL y z) = XMUL (XMUL x y) z) /\ (!x y. XMUL x y = XMUL y x) /\
     (!x. XMUL T x = x) /\ (!x. XMUL F x = F) /\
     (!x y z. XMUL x (XR y z) = XR (XMUL x y) (XMUL x z)) /\ (!x. XPOW x 0 = T) /\
     (!x n. XPOW x (SUC n) = XMUL x (XPOW x n))`,
    REWRITE_TAC[XR;XMUL;XPOW] THEN REPEAT STRIP_TAC THEN CONV_TAC TAUT)
  and rth = prove
   (`(!x. XNEG x = XMUL T x) /\ (!x y. XSUB x y = XR x (XMUL T y))`,
    REWRITE_TAC[XR;XMUL;XNEG;XSUB]) in
  SEMIRING_NORMALIZERS_CONV sth rth
    ((fun t -> t = `T` || t = `F`),BOOL_CONV,BOOL_CONV,BOOL_POW_CONV) (<);;
let BOOL_RING,BOOL_IDEAL = RING_AND_IDEAL_CONV
  (bdest,bmk,REWRITE_CONV[],`XNEG`,`XR`,`XSUB`,`XINV`,`XMUL`,`XDIV`,`XPOW`,
   prove
    (`(!x. XMUL F x = F) /\ (!x y z. (XR x y = XR x z) <=> (y = z)) /\
      (!w x y z. (XR (XMUL w y) (XMUL x z) = XR (XMUL w z) (XMUL x y)) <=>
                 (w = x) \/ (y = z))`,
     REWRITE_TAC[XR;XMUL] THEN REPEAT GEN_TAC THEN CONV_TAC TAUT),
   prove(`!x y. ~(x = y) <=> ?z. XMUL (XSUB x y) z = T`,
    REWRITE_TAC[XR;XMUL;XSUB] THEN MESON_TAC[]),
   BPOLY_C);;
let bring tm = with_counts (fun () -> sthm(BOOL_RING tm));;
