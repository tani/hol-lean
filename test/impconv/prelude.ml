#directory "+unix";;
#load "unix.cma";;
(* Upstream this tactic raises an exception other than Failure if nothing can be rewritten. *)
let CASE_REWRITE_TAC th =
  let tac = CASE_REWRITE_TAC th in
  fun g -> try tac g with Unchanged -> failwith "Unchanged";;
(* Implicational rewriting often does not terminate.  Cases that take too long are given up;
   the exception is not a Failure, so no tactic catches it, except TARGET_REWRITE_TAC. *)
exception Timeout;;
let give_up = ref false;;
unset_jrh_lexer;;
let timer t = ignore(Unix.setitimer Unix.ITIMER_REAL {Unix.it_interval = 0.; it_value = t});;
set_jrh_lexer;;
Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ ->
  give_up := true; timer 0.5; raise Timeout));;
let case n f =
  give_up := false; timer 1.;
  let r = try "ok: " ^ f() with Failure m -> "error: " ^ m | Timeout -> "" in
  timer 0.;
  Printf.fprintf out "%d\t%s\n%!" n (if !give_up then "timeout" else String.escaped r);;
