(* Run a function with the reports of smt_verbose going to a buffer; the numbers of the first *)
(* line are added to the result or to the message of the failure.                             *)
let with_stats f =
  let buf = Buffer.create 1000 in
  let fs = Format.pp_get_formatter_out_functions Format.std_formatter () in
  Format.print_flush();
  Format.pp_set_formatter_out_functions Format.std_formatter
    {fs with out_string = Buffer.add_substring buf; out_flush = (fun () -> ());
             out_newline = (fun () -> Buffer.add_char buf '\n')};
  smt_verbose := true;
  let restore() = Format.print_flush(); smt_verbose := false;
    Format.pp_set_formatter_out_functions Format.std_formatter fs in
  let stats() =
    let line = try List.hd(String.split_on_char '\n' (Buffer.contents buf)) with _ -> "" in
    let nums = List.filter (fun w -> w <> "" && w.[0] >= '0' && w.[0] <= '9')
      (String.split_on_char ' ' line) in
    " [" ^ String.concat ", " nums ^ "]" in
  let r = try let s = f() in restore(); s ^ stats()
          with Failure m -> restore(); "failure " ^ m ^ stats() in r;;
let smt ths tm = with_stats (fun () -> sthm(SMT ths tm));;
let smtl n ths tm = with_stats (fun () -> sthm(GEN_SMT n ths tm));;
let smtd n ths tm = let d = !smt_depth in smt_depth := n;
  let r = smt ths tm in smt_depth := d; r;;
(* SAT_RULE as in sat.ml, but with statistics *)
let sat_statistics =
  let t = `T` and f = `F`
  and conv =
    GEN_REWRITE_CONV TOP_DEPTH_CONV [SAT_TRUTH_CLAUSES; COND_CLAUSES] in
  let prove tm =
    let s = sat_create() and vars = Hashtbl.create 1000 in
    let rec lit tm =
      match tm with
        Comb(Const("~",_),t) -> lit t lxor 1
      | _ -> try 2 * Hashtbl.find vars tm with Not_found ->
             let v = sat_newvar s tm in
             Hashtbl.add vars tm v;
             ignore(sat_define s lit v tm);
             2 * v in
    List.iter (fun th ->
      let c = concl th in
      sat_addclause s (if c = f then [] else map lit (sat_disjuncts c))
       (Sat_thm(lazy(if c = f then th else EQ_MP (SAT_FALSIFY c) th))))
     (SAT_CONJUNCTS(ASSUME(mk_neg tm)));
    ignore(sat_solve s (fun () -> false));
    Printf.sprintf " [%d, %d, %d, %d]" s.nvars s.nclauses s.ndecisions s.nconflicts in
  fun tm ->
    let tm' = rand(concl(conv tm)) in
    if tm' = t then "" else prove (sat_alpha tm');;
let sat tm = let th = SAT_RULE tm in sthm th ^ sat_statistics tm;;
let pr (a,b) = sthm a ^ " ## " ^ sthm b;;
let genvars() = string_of_int(!smt_lemma_index) ^ " " ^ String.concat ", " (!smt_interpreted) ^
  " " ^ String.concat ", " (sort (<) (!smt_simp_heads)) ^
  " # " ^ String.concat ", " (sort (<) (!smt_simp_ops));;
let lemmas() = String.concat " ## " (map (fun q -> stmt q.qthm ^
  " # " ^ String.concat "; " (map string_of_term q.qpats) ^
  " # " ^ String.concat "; " (map string_of_term q.qfuns)) (!smt_lemmas));;
let seq a b = a ^ " ## " ^ b;;
let simpat = SMT_SIMP_AT_CONV;;
(* theorems kept from one case to another *)
let saved = Hashtbl.create 10;;
let th n = try Hashtbl.find saved n with Not_found -> failwith ("thm: there is no theorem " ^ n);;
let save n th = Hashtbl.replace saved n th; stmt th;;
let save2 n (a,b) = Hashtbl.replace saved (n ^ "_1") a; Hashtbl.replace saved (n ^ "_2") b;
  stmt a ^ " ## " ^ stmt b;;
let quotient ty (a:string) (b:string) r = define_quotient_type ty (a,b) r;;
let lift_fn ty refl trans n wth = lift_function (th (ty ^ "_2")) (refl,trans) n wth;;
let lift_thm ty (refl:thm) (sym:thm) (trans:thm) trths x =
  lift_theorem (th (ty ^ "_1"),th (ty ^ "_2")) (refl,sym,trans) trths x;;
(* --- compute.ml *)
let cbv ths = Compute.CBV_CONV (Compute.new_compset ths);;
let wcbv ths = Compute.WEAK_CBV_CONV (Compute.new_compset ths);;
let boolset ths = let cs = Compute.bool_compset() in Compute.add_thms ths cs; cs;;
let basicset ths = let cs = Compute.basic_compset() in Compute.add_thms ths cs; cs;;
let cbvb ths = Compute.CBV_CONV (boolset ths) and wcbvb ths = Compute.WEAK_CBV_CONV (boolset ths);;
let cbvr ths = Compute.CBV_CONV (basicset ths) and wcbvr ths = Compute.WEAK_CBV_CONV (basicset ths);;
let skip c n ths = let cs = boolset ths in Compute.set_skip cs c (Some n); cs;;
let cbvs c n ths = Compute.CBV_CONV (skip c n ths) and wcbvs c n ths = Compute.WEAK_CBV_CONV (skip c n ths);;
let withconv c n ths = let cs = boolset ths in
  Compute.add_conv (c,n,GEN_REWRITE_CONV I [MULT_CLAUSES]) cs; Compute.WEAK_CBV_CONV cs;;
let scrubbed c ths ths' = let cs = boolset ths in
  Compute.scrub_const cs c; Compute.add_thms ths' cs; Compute.CBV_CONV cs;;
let scrubbed_thms ths ths' = let cs = boolset ths in
  Compute.scrub_thms ths' cs; Compute.CBV_CONV cs;;
let items cs = String.concat " ## " (map (fun (s,l) -> s ^ ": " ^ String.concat " # "
    (map (function Compute.Conversion _ -> "conversion" | Compute.Rrules l -> sths l) l))
  (sort (fun (a,_) (b,_) -> a <= b) (filter (fun (_,l) -> l <> []) (Compute.listItems cs))));;
let boolitems ths = items (boolset ths) and basicitems ths = items (basicset ths);;
let addfuns ths = Compute.add_funs ths; items Compute.the_compset;;
let delconsts l = Compute.del_consts l; items Compute.the_compset;;
let delfuns l = Compute.del_funs l; items Compute.the_compset;;
let EVAL_CONV = Compute.EVAL_CONV and EVAL_RULE = Compute.EVAL_RULE and EVAL_TAC = Compute.EVAL_TAC
and RESTR_EVAL_CONV = Compute.RESTR_EVAL_CONV and RESTR_EVAL_RULE = Compute.RESTR_EVAL_RULE
and RESTR_EVAL_TAC = Compute.RESTR_EVAL_TAC
and lazyfy_thm = Compute.lazyfy_thm and strictify_thm = Compute.strictify_thm;;
(* The hooks of SMT: a toy theory of <, and evaluation of n + 0 *)
let order rep lits =
  let lts = mapfilter (fun l -> match l with
      Comb(Comb(Const("<",_),a),b) -> l,a,b | _ -> fail()) lits in
  if exists (can (find_term (fun t -> t = `ODD`))) lits then failwith "odd" else
  flat (map (fun (l1,a,b) -> mapfilter (fun (l2,c,d) ->
    if rep b <> rep c then fail() else
    let th = if b = c then ASSUME l2 else
      EQ_MP (SYM(AP_THM (AP_TERM `(<)` (ASSUME(mk_eq(b,c)))) d)) (ASSUME l2) in
    MATCH_MP LT_TRANS (CONJ (ASSUME l1) th)) lts) lts);;
let hooks() =
  extend_smt_values (fun tm -> match tm with Comb(Const("NUMERAL",_),_) -> true | _ -> false)
    [`m + n:num`,GEN_REWRITE_CONV I [ADD_0]];
  smt_theories := !smt_theories @ ["order",order];
  smt_interpreted := "<" :: !smt_interpreted;
  smt_commutative := "+" :: !smt_commutative;
  extend_smt_lemmas [LT_REFL; ADD_ASSOC]; genvars();;
