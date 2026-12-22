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
let all_types() = String.concat " " (sort (<) (map (fun (s,n) -> s ^ "/" ^ string_of_int n) (types())));;
let all_constants() = String.concat " " (sort (<) (map (fun (s,ty) -> s ^ ":" ^ string_of_type ty) (constants())));;
let mono() = String.concat " ## " (map stmt (!monotonicity_theorems));;
let tm t = string_of_term t ^ " # " ^ stmt(REFL t);;
let ty t = string_of_type t;;
let chr n = tm(mk_char(Char.chr n));;
let code t = string_of_int(Char.code(dest_char t));;
let str s = tm(mk_string s);;
let dstr t = dest_string t;;
let trip s = dest_string(mk_string s);;
let quoted s = tm(parse_term s);;
let range a b = map (fun i -> mk_numeral(num i)) (a--b);;
(* conversions on long lists *)
let long f n = sthm(f (mk_flist(range 1 n)));;
let LEN l = LENGTH_CONV(list_mk_icomb "LENGTH" [l]);;
let REV l = REVERSE_CONV(list_mk_icomb "REVERSE" [l]);;
let ELN n l = EL_CONV(list_mk_icomb "EL" [mk_numeral(num n); l]);;
let SEQ t n = LIST_OF_SEQ_CONV(list_mk_icomb "list_of_seq" [t; mk_numeral(num n)]);;
let streq s1 s2 = sthm(STRING_EQ_CONV(mk_eq(mk_string s1,mk_string s2)));;
let by_conv (c:conv) t = c t;;
let raw s = snd(define_type s);;
let mkl l ty = mk_list(l,ty) and mkfl = mk_flist;;
