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
  let r = try "ok: " ^ f() with Failure m -> "error: " ^ m
    | Noparse -> "error: Noparse" | Timeout -> "" in
  timer 0.;
  Printf.fprintf out "%d\t%s\n%!" n (if !give_up then "timeout" else String.escaped r);;
let smt ths tm = sthm(SMT ths tm);;
let all_types() = String.concat " " (sort (<) (map (fun (s,n) -> s ^ "/" ^ string_of_int n) (types())));;
(* hashek is from thecops.ml, which is not ported *)
let all_constants() = String.concat " " (sort (<) (map (fun (s,ty) -> s ^ ":" ^ string_of_type ty) (filter (fun (s,_) -> s <> "hashek") (constants()))));;
let define s = let ith,rth = define_type s in stmt ith ^ " ## " ^ stmt rth;;
let parse s = String.concat " ; " (map (fun (ty,l) -> string_of_type ty ^ " = " ^
  String.concat " | " (map (fun (c,tys) -> String.concat " " (c :: map string_of_type tys)) l))
  (parse_inductive_type_specification s));;
let convs th = String.concat " ## " (map (fun (tm,_) -> string_of_term tm) (constructors_distinct_convs th));;
let raw s = snd(define_type s);;
(* The definitions of the file SPECS *)
let dt = let ch = open_in (Sys.getenv "SPECS") in
  let rec lines() = match (try Some(input_line ch) with End_of_file -> None) with
      Some l -> let ls = lines() in l::ls
    | None -> [] in
  let t0 = Sys.time() in
  let rs = map (fun s ->
    let t1 = Sys.time() in
    let r = try let a,b = define_type s in stmt a,stmt b with Failure m -> let e = "failure " ^ m in e,e in
    Printf.printf "TIME %.3f %s\n" (Sys.time() -. t1) s; r) (lines()) in
  Printf.printf "TOTAL %.3f\n" (Sys.time() -. t0);
  Array.of_list rs;;
let dt_ind n = fst(dt.(n)) and dt_rec n = snd(dt.(n));;
let DLIST_C tm = tryfind (fun (_,c) -> c tm) (constructors_distinct_convs list_RECURSION);;
let DNUM_C tm = tryfind (fun (_,c) -> c tm) (constructors_distinct_convs num_RECURSION);;
let RECTYPE_C tm = REWRITES_CONV (!basic_rectype_net) tm;;
let DISTINCT_C tm = REWRITES_CONV (!constructors_distinct_net) tm;;
