#directory "+unix";;
#load "unix.cma";;
(* A search that does not end is given up.  The exception is not a Failure, so no tactic
   catches it. *)
exception Timeout;;
let give_up = ref false;;
unset_jrh_lexer;;
let timer t = ignore(Unix.setitimer Unix.ITIMER_REAL {Unix.it_interval = 0.; it_value = t});;
let time_limit = float_of_string (Sys.getenv "TIME_LIMIT");;
(* The number of the next clause, without counting it. *)
let clause_id =
  let extra = ref 0 in
  fun () -> let n = Metis_prover.Clause.newId () - !extra in incr extra; n;;
let hash s = let h = ref 7 in String.iter (fun c -> h := (!h * 31 + Char.code c) land 0xFFFFFFF) s; !h;;
set_jrh_lexer;;
Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ ->
  give_up := true; timer 0.5; raise Timeout));;
(* The counters show whether the search was the same. *)
let case n f =
  give_up := false; timer time_limit;
  let t = Sys.time() in
  let r = try "ok: " ^ f() with Failure m -> "error: " ^ m | Timeout -> ""
    | Metis_prover.Useful.Bug m -> "error: " ^ m
    | Assert_failure _ -> "error: assertion" | Not_found -> "error: Not_found"
    | Invalid_argument m -> "error: " ^ m in
  timer 0.;
  prerr_endline (Printf.sprintf "TIME %d %.3f" n (Sys.time() -. t));
  Printf.fprintf out "%d\t%s\n%!" n
    (Printf.sprintf "%s [%d %d]" (if !give_up then "timeout" else String.escaped r)
      (clause_id()) (!Metis_prover.Useful.generator));;
(* The proof as the prover finds it: its size and a hash, the hash of the clauses that it
   is made of, and the next random number *)
let mproof ths tm =
  let _,gls,_ = Metis.FOL_PREPARE_TAC ths ([],tm) in
  let asl,_ = hd gls in
  Meson.reset_vars(); Meson.reset_consts(); Random.init 0;
  let rules = Metis_generate.metis_of_clauses (map snd asl) in
  let res = Metis_prover.Loop.run rules in
  let rec go th =
    Metis_prover.Thm.toString th ^ "(" ^
      String.concat "," (map go (snd (Metis_prover.Thm.inference th))) ^ ")" in
  let s = go res in
  Printf.sprintf "%d %d %s" (String.length s) (hash s) (if String.length s < 1500 then s else "");;
(* --- firstorder.ml *)
let sfol f x = Meson.reset_consts(); Mapping.reset_vars(); f x;;
let sjoin l = String.concat " " l;;
let rec sfterm = function
    Fvar n -> "v" ^ string_of_int n
  | Fnapp(n,l) -> "(" ^ sjoin (string_of_int n :: map sfterm l) ^ ")";;
let sfatom (n,l) = "(" ^ sjoin (string_of_int n :: map sfterm l) ^ ")";;
let rec sfform = function
    Atom a -> sfatom a
  | Conj(p,q) -> "(and " ^ sfform p ^ " " ^ sfform q ^ ")"
  | Disj(p,q) -> "(or " ^ sfform p ^ " " ^ sfform q ^ ")"
  | Forallq(n,p) -> "(all " ^ string_of_int n ^ " " ^ sfform p ^ ")";;
let folform consts tm = sfol (fun tm -> sfform (Mapping.fol_of_form [] consts tm)) tm;;
(* the literal, translated back *)
let folback consts tm = sfol (fun tm ->
  let l = Mapping.fol_of_literal [] consts tm in
  string_of_term (Mapping.hol_of_literal (Mapping.mk_hol_of_var [REFL tm]) l)) tm;;
let folrules ths = sfol (fun ths -> sjoin (map (fun (n,rs) -> string_of_int n ^ ": " ^
  sjoin (map (fun ((hs,(p,l)),(k,th)) -> "[" ^ sjoin (map sfatom hs) ^ " ==> " ^
    sfatom (p,l) ^ " " ^ string_of_int k ^ " " ^ string_of_thm th ^ "]") rs))
  (Mapping.fol_of_hol_clauses ths))) ths;;
let sil l = "[" ^ String.concat "," (map string_of_int l) ^ "]";;
let utils n (l:int list) =
  let open Utils.List in
  let s2 (a,b) = sil a ^ sil b in
  let s3 (x,p) = string_of_int x ^ s2 p in
  let t f x = try f x with Failure _ | Not_found -> "fail" in
  let step a x = (a + x,a * x) in
  let sm (a,b) = string_of_int a ^ sil b in
  sjoin [sjoin (map s3 (list_rest l)); t (fun l -> s3 (nth_rest n l)) l;
    t (fun l -> sil (insert_at n 77 l)) l; t (fun l -> s2 (take_drop n l)) l;
    t (fun l -> sil (take n l)) l;
    t (fun l -> let a,b = findi (fun i x -> i + x > n) l in sil [a;b]) l;
    sil (concat_map (fun x -> [x;x+1]) l); t (fun l -> string_of_int (last l)) l;
    sil (union1 l [1;2;n]); sil (union2 l [1;2;n]);
    t (fun l -> string_of_int (fold_right1 (-) l)) l;
    sm (fold_left_map step n l); sm (fold_right_map step n l); sm (fold_map step n l);
    sil (filter_map (fun x -> if x > n then Some (x * 2) else None) l);
    string_of_bool (exists_unique (fun x -> x = n) l)];;
let u0 = utils 0 and u1 = utils 1 and u2 = utils 2 and u3 = utils 3;;
let split n = Metis.split_limit := n; "";;
