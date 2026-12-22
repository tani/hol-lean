#load "str.cma";;
(* Writes the state of parser and printer, and the results of upstream on the test
   cases, one per line with fields separated by tabs, to the file ORC_OUT.
   The cases are the lines of types.txt and terms.txt in ORC_DIR, and all theorems
   of the database: printed, and the conclusion parsed again from what was printed. *)
let out = open_out (Sys.getenv "ORC_OUT");;
let esc s = String.escaped s;;
let line l = output_string out (String.concat "\t" l); output_char out '\n';;
let sexp l = "(" ^ String.concat " " l ^ ")";;
let rec pty = function
    Tyvar v -> sexp ["v"; esc v]
  | Tyapp(c,l) -> sexp ("t" :: esc c :: List.map pty l);;
let rec ptm = function
    Var(x,ty) -> sexp ["v"; esc x; pty ty]
  | Const(c,ty) -> sexp ["c"; esc c; pty ty]
  | Comb(s,t) -> sexp ["@"; ptm s; ptm t]
  | Abs(v,t) -> sexp ["l"; ptm v; ptm t];;
let parse_case s =
  let r = try let tm = parse_term s in ["ok"; ptm tm; esc (string_of_term tm)]
          with Failure m -> ["error"; esc m; ""]
             | Noparse -> ["error"; "Noparse"; ""] | Match_failure _ -> ["error"; "Match_failure"; ""] in
  line (["parse"; esc s] @ r);;
let type_case s =
  let r = try let ty = parse_type s in ["ok"; pty ty; esc (string_of_type ty)]
          with Failure m -> ["error"; esc m; ""]
             | Noparse -> ["error"; "Noparse"; ""] | Match_failure _ -> ["error"; "Match_failure"; ""] in
  line (["type"; esc s] @ r);;
let state () =
  line ["reset"];
  List.iter (fun (n,k) -> line ["tyconst"; esc n; string_of_int k]) (List.rev (types()));
  List.iter (fun (n,ty) -> line ["const"; esc n; pty ty]) (List.rev (constants()));
  List.iter (fun (s,(p,a)) -> line ["infix"; esc s; string_of_int p; a]) (infixes());
  List.iter (fun s -> line ["binder"; esc s]) (binders());
  List.iter (fun s -> line ["prefix"; esc s]) (prefixes());
  List.iter (fun s -> line ["reserved"; esc s]) (reserved_words());
  List.iter (fun (s,(c,ty)) -> line ["interface"; esc s; esc c; pty ty]) (List.rev !the_interface);
  List.iter (fun (s,ty) -> line ["skeleton"; esc s; pty ty]) (List.rev !the_overload_skeletons);
  List.iter (fun (s,ty) -> line ["abbrev"; esc s; pty ty]) (type_abbrevs());
  List.iter (fun (s,ty) -> line ["implicit"; esc s; pty ty]) (List.rev !the_implicit_types);;
let thm_case (_,th) =
  line ("thm" :: ptm (concl th) :: esc (string_of_thm th) :: map ptm (hyp th));;
let nl l = String.concat "\n" (Str.split_delim (Str.regexp_string "<NL>") l);;
let cases f file =
  let ic = open_in file in
  (try while true do let l = input_line ic in if l <> "" then f (nl l) done with End_of_file -> ());
  close_in ic;;

state ();;
cases type_case (Filename.concat (Sys.getenv "ORC_DIR") "types.txt");;
cases parse_case (Filename.concat (Sys.getenv "ORC_DIR") "terms.txt");;
List.iter thm_case !theorems;;
List.iter (fun (_,th) -> parse_case (string_of_term (concl th))) !theorems;;
close_out out;;
print_string "\nDUMPED\n";;
