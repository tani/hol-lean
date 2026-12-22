#directory "+unix";;
#load "unix.cma";;
(* A search that does not end is given up.  The exception is not a Failure, so no tactic
   catches it. *)
exception Timeout;;
let give_up = ref false;;
unset_jrh_lexer;;
let timer t = ignore(Unix.setitimer Unix.ITIMER_REAL {Unix.it_interval = 0.; it_value = t});;
let time_limit = float_of_string (Sys.getenv "TIME_LIMIT");;
(* Hide the numbers of invented type variables. *)
let mask s =
  let n = String.length s and b = Buffer.create (String.length s) in
  let digit i = i < n && s.[i] >= '0' && s.[i] <= '9' in
  let rec go i = if i < n then
    if s.[i] = '?' && digit (i + 1) then (Buffer.add_string b "?N"; skip (i + 1))
    else (Buffer.add_char b s.[i]; go (i + 1))
  and skip i = if digit i then skip (i + 1) else go i in
  go 0; Buffer.contents b;;
let hash s = let h = ref 7 in String.iter (fun c -> h := (!h * 31 + Char.code c) land 0xFFFFFFF) s; !h;;
set_jrh_lexer;;
Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ ->
  give_up := true; timer 0.5; raise Timeout));;
let case n f =
  give_up := false; timer time_limit;
  let t = Sys.time() in
  let r = try "ok: " ^ f() with Failure m -> "error: " ^ m | Timeout -> ""
    | Assert_failure _ -> "error: assertion" | Not_found -> "error: Not_found"
    | Invalid_argument m -> "error: " ^ m in
  timer 0.;
  (* what printers have left behind when they were interrupted *)
  if !give_up then
    (ignore (string_of_thm TRUTH); ignore (string_of_term `T`); ignore (string_of_type bool_ty);
     Meson.reset_consts(); ignore (Meson.fol_of_const `T`);
     let l = 2,[] in
     ignore (Print.string_of_lit l); ignore (Print.string_of_lits [l]);
     ignore (Print.string_of_fterm (Fnapp(2,[]))));
  prerr_endline (Printf.sprintf "TIME %d %.3f" n (Sys.time() -. t));
  Printf.fprintf out "%d\t%s\n%!" n (if !give_up then "error: timeout" else String.escaped (mask r));;
(* The messages with copverb: their size, a hash, and the text if it is short *)
let traced f =
  let buf = Buffer.create 10000 in
  let fmt = Format.std_formatter in
  Format.pp_print_flush fmt ();
  let old,oldf = Format.pp_get_formatter_output_functions fmt () in
  Format.pp_set_formatter_output_functions fmt
    (fun s p n -> if Buffer.length buf > 50000000 then raise Timeout else Buffer.add_substring buf s p n)
    (fun () -> ());
  copverb := true;
  let r = try let s = f() in (fun () -> s) with e -> (fun () -> raise e) in
  copverb := false;
  (try Format.pp_print_flush fmt () with Timeout -> ());
  Format.pp_set_formatter_output_functions fmt old oldf;
  let r = try r() with Failure m -> "failed: " ^ m | Assert_failure _ -> "failed: assertion" in
  let s = mask (Buffer.contents buf) in
  let n = String.length s in
  let s = if n > 0 && s.[n-1] = '\n' then String.sub s 0 (n-1) else s in
  let n = String.length s in
  Printf.sprintf "%s [%d %d %s]" r n (hash s) (if n < 3000 then s else "");;
let trace tac tm = traced (fun () -> sthm(prove(tm,tac)));;
(* --- the parts *)
let sjoin l = String.concat " " l;;
let fst3 (a,_,_) = a;;
let sints l = "[" ^ String.concat "," (map string_of_int l) ^ "]";;
let strom n (l:int list) =
  let open Strom in
  let l1() = of_list l and l2() = of_list [1;2;n] in
  let s l = sints (to_list l) in
  let r = ref [] in
  iter (fun x -> r := x :: !r) (l1());
  sjoin [s nil; s (cons n (l1())); s (append (l1()) (l2())); sints !r; s (map (fun x -> x * x) (l1()));
    s (mapi (fun i x -> i * x) (l1())); s (take n (l1())); s (take_while (fun x -> x > n) (l1()));
    s (filter (fun x -> x > n) (l1()));
    s (filter_map (fun x -> if x > n then Some (x + 1) else None) (l1()));
    s (concat (map (fun x -> of_list [x;n]) (l1())));
    s (concat_map (fun x -> if x > n then of_list [x;-x] else nil) (l1()));
    s (cache (fun () -> l1())); s (cut (l1()) (l2())); s (take 3 (integers_from n))];;
let s0 = strom 0 and s1 = strom 1 and s2 = strom 2;;
let eqaxs b tms = sjoin (map sthm (Equality.create_eq_axs b tms));;
let start_fol() = Mapping.reset_vars(); Meson.reset_consts();;
let toform consts tm = Mapping.fol_of_form [] consts tm;;
(* the matrix, its positive part, sizes, and the places of its literals *)
let ncmat consts tm =
  start_fol();
  let open Ncmatrix in
  let m0 = matrix_of_form (toform consts tm) in
  let m = index_matrix m0 in
  let sm m = Ncprint.string_of_matrix m in
  Ncdatabase.matrix2db m;
  let entry ((p,a),cl) =
    let b,c = Extclause.matBC_of_clause_ext (Extclause.offset_clause_ext 3 cl) in
    Print.string_of_lit (p,a) ^ ": " ^ Ncprint.string_of_nclause b ^ " " ^ sm c ^ " " ^
    sjoin (map (fun (cl,args,g,v) ->
      let (l,r),w = Extclause.litext_of_clause_ext cl in
      Printf.sprintf "(%d %s %b %d %s %s %s)" (fst (fst3 cl)) (sints (snd (fst3 cl))) g v
        (Ncprint.string_of_nclause l) (Ncprint.string_of_nclause r)
        (sjoin (map Print.string_of_fterm args)))
      (Ncdatabase.db_entries (p,a))) in
  sjoin [sm m0; sm (matrix_positive m); sm (offset_matrix 30 m);
    Ncprint.string_of_iclause_i (hd m); string_of_int (iclause_offset (hd m));
    string_of_int (matrix_max_var (-1) m);
    Ncprint.string_of_nclause (clause_of_matrix m0);
    sjoin (map entry (Extclause.assert_matrix m))];;
(* unification of the literals, the second one renamed, with both kinds of substitutions *)
module Unif (Sub : Substitution) = struct
  let t f = try f() with Sub.Unify -> "Unify" | Failure m -> m | Invalid_argument m -> m
  let list s = sjoin (map (fun (v,t) -> Printf.sprintf "%d:%s" v (Print.string_of_fterm t)) (Sub.to_list s))
  let go off (p,a) (q,b) (r,c) =
    let l = Print.string_of_lit in
    let show s = sjoin [list s; l (Sub.inst_lit s (p,a)); l (Sub.inst_lit s (q,b));
      string_of_bool (Sub.ground_lit s (p,a)); t (fun () -> string_of_bool (Sub.eq_lit s (p,a) (q,b)));
      t (fun () -> string_of_bool (Sub.eq_lit s (p,a) (r,c)))] in
    let e = Sub.empty 1000 in
    let r1 = t (fun () -> show (Sub.unify_lit e (p,a) (q,b))) in
    let r2 = t (fun () -> show (Sub.unify_tms_off off (Sub.empty 1000) a b)) in
    let r3 = t (fun () -> let s = Sub.unify_tms_off off (Sub.empty 1000) a b in show (Sub.unify_tms s a c)) in
    String.concat " | " [r1; r2; r3]
end;;
module Unif_list = Unif(Substlist);;
module Unif_array = Unif(Substarray);;
let unif l1 l2 l3 =
  start_fol();
  let f = Mapping.fol_of_literal [] [] in
  let a = f l1 in let b = f l2 in let c = f l3 in
  let x = Unif_list.go 7 a b c and y = Unif_array.go 7 a b c in
  if x = y then x else x ^ " ## " ^ y;;
let lits l =
  start_fol(); let l = map (Mapping.fol_of_literal [] []) l in
  sjoin [Print.string_of_lits l; string_of_int (Database.clause_max_var l);
    sjoin (map (fun l -> string_of_bool (Fol_term.lit_ground l)) l)];;
let db ths lit =
  start_fol(); Database.axioms2db ths;
  let (p,_) = Mapping.fol_of_literal [] [] lit in
  sjoin (map (fun (a,r,v,(n,th)) -> Printf.sprintf "(%s ; %s ; %d %d %s)"
    (sjoin (map Print.string_of_fterm a)) (Print.string_of_lits r) v n (sthm th))
    (Database.db_entries (p,[])));;
let cop c1 c2 c3 comp il ir sym = {Cop.cut1 = c1; cut2 = c2; cut3 = c3; comp = comp;
  improved_lemmas = il; improved_regularity = ir; add_eq_symmetry = sym};;
let nocut = cop false false false 7 true true true;;
let old = cop true true true 7 false false false;;
let cut3 = cop false false true 2 false true true;;
let cut2 = cop false true false 1 true false false;;
let dcl ths p = sthm(Ncrecon.DISJ_CASES_LIST p ths);;
let contradiction a b = sthm(Ncrecon.CONTRADICTION a b);;
