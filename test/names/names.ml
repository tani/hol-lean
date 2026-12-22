unset_jrh_lexer;;
(* Write the names that the last file has bound at toplevel, with their types, to the channel. *)
let names_out = open_out (Sys.getenv "NAMES_OUT");;
(* Names of the module Format of OCaml, which printer.ml includes, are left out. *)
let format_names =
  let _,md = Env.find_module_by_name (Longident.Lident "Format") !Toploop.toplevel_env in
  match Env.scrape_alias !Toploop.toplevel_env md.Types.md_type with
    Types.Mty_signature sg -> List.filter_map (function
        Types.Sig_value(id,_,_) -> Some(Ident.name id) | _ -> None) sg
  | _ -> [];;
let names_env = ref (!Toploop.toplevel_env);;
let dump_names file =
  let old = !names_env in
  let env = !Toploop.toplevel_env in
  let typ ty = String.concat " " (List.filter (fun s -> s <> "")
    (String.split_on_char ' ' (String.map (fun c -> if c = '\n' then ' ' else c)
      (Format.asprintf "%a" Printtyp.type_scheme ty)))) in
  let line kind name s = Printf.fprintf names_out "%s\t%s\t%s\t%s\n" file kind name s in
  let rec sign pre env sg = List.iter (function
      Types.Sig_value(id,vd,_) -> line "val" (pre ^ Ident.name id) (typ vd.Types.val_type)
    | Types.Sig_module(id,_,md,_,_) -> modu pre env (Ident.name id) md.Types.md_type
    | _ -> ()) sg
  and modu pre env name mty =
    line "module" (pre ^ name) "";
    match Env.scrape_alias env mty with
      Types.Mty_signature sg -> sign (pre ^ name ^ ".") env sg
    | _ -> () in
  List.iter (fun id ->
    let n = Ident.name id in
    if not (List.mem n ["names_env"; "dump_names"]) then begin
    (try let _,vd = Env.find_value_by_name (Longident.Lident n) env in
         let is_new = try let _,vo = Env.find_value_by_name (Longident.Lident n) old in vo != vd
                      with Not_found -> true in
         if is_new && not (file = "printer.ml" && List.mem n format_names) then line "val" n (typ vd.Types.val_type) with _ -> ());
    (if Char.uppercase_ascii n.[0] = n.[0] && Char.lowercase_ascii n.[0] <> n.[0] then
     try let p,md = Env.find_module_by_name (Longident.Lident n) env in
         let is_new = try let q,_ = Env.find_module_by_name (Longident.Lident n) old in not (Path.same p q)
                      with Not_found -> true in
         if is_new then modu "" env n md.Types.md_type with _ -> ()) end)
    (List.sort_uniq compare (Env.diff old env));
  flush names_out; names_env := !Toploop.toplevel_env;;
set_jrh_lexer;;
