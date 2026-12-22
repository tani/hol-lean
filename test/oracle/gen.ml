(* Random test cases, evaluated by the upstream functions.  This text is
   appended to the output of extract.sh.  Arguments: seed, number of rounds.
   One case per line: operation, inputs, results; fields separated by tabs. *)

module R = Random;;

(* ---- Sharing.  Upstream tests physical equality, so every function is run on
   inputs without any sharing and on inputs with maximal sharing. ---- *)

let rec copy_ty = function
    Tyvar v -> Tyvar v
  | Tyapp(c,l) -> Tyapp(c,List.map copy_ty l);;
let rec copy = function
    Var(x,ty) -> Var(x,copy_ty ty)
  | Const(c,ty) -> Const(c,copy_ty ty)
  | Comb(s,t) -> let s = copy s in Comb(s,copy t)
  | Abs(v,t) -> let v = copy v in Abs(v,copy t);;

let memo tab x = try Hashtbl.find tab x with Not_found -> Hashtbl.add tab x x; x;;
let tytab : (hol_type,hol_type) Hashtbl.t = Hashtbl.create 1000;;
let tmtab : (term,term) Hashtbl.t = Hashtbl.create 1000;;
let rec share_ty ty = memo tytab (match ty with
    Tyvar _ -> ty
  | Tyapp(c,l) -> Tyapp(c,List.map share_ty l));;
let rec share tm = memo tmtab (match tm with
    Var(x,ty) -> Var(x,share_ty ty)
  | Const(c,ty) -> Const(c,share_ty ty)
  | Comb(s,t) -> Comb(share s,share t)
  | Abs(v,t) -> Abs(share v,share t));;

(* ---- Printing as s-expressions ---- *)

let sexp l = "(" ^ String.concat " " l ^ ")";;
let rec pty = function
    Tyvar v -> sexp ["v"; v]
  | Tyapp("bool",[]) -> "bool"
  | Tyapp("fun",[a;b]) -> sexp ["fn"; pty a; pty b]
  | Tyapp(c,l) -> sexp ("app" :: c :: List.map pty l);;
let rec ptm = function
    Var(x,ty) -> sexp ["var"; x; pty ty]
  | Const(c,ty) -> sexp ["const"; c; pty ty]
  | Comb(s,t) -> sexp ["comb"; ptm s; ptm t]
  | Abs(Var(x,ty),t) -> sexp ["abs"; x; pty ty; ptm t]
  | Abs _ -> failwith "ptm";;
let pbool b = if b then "true" else "false";;
let ptyi i = sexp (List.map (fun (t,v) -> sexp [pty t; pty v]) i);;
let ptmi i = sexp (List.map (fun (t,v) -> sexp [ptm t; ptm v]) i);;
let plist p l = sexp (List.map p l);;
let emit l = print_string (String.concat "\t" l); print_char '\n';;

(* ---- Generators: few names and few types, so that captures and clashes are
   frequent ---- *)

let pick l = List.nth l (R.int (List.length l));;
let a = Tyvar "A" and b = Tyvar "B" and c = Tyvar "C" and bool = Tyapp("bool",[]);;
let fn s t = Tyapp("fun",[s;t]);;
let rec gen_ty n =
  if n = 0 || R.int 3 > 0 then pick [a;a;a;b;b;b;c;bool] else
  match R.int 5 with
    0 -> Tyapp("list",[gen_ty (n-1)])
  | 1 -> let s = gen_ty (n-1) in Tyapp("prod",[s;gen_ty (n-1)])
  | 2 -> Tyapp("ind",[])
  | _ -> let s = gen_ty (n-1) in fn s (gen_ty (n-1));;
let small_ty () = pick [a;a;a;b;b;b;c;bool;fn a b;fn a a];;
let gen_name () = pick ["x";"x";"x";"x'";"x'";"x''";"y";"y'"];;
let rec gen_tm n ty =
  let atom () = if R.int 8 = 0 then Const(pick ["c";"d";"x"],ty)
                else Var(gen_name(),ty) in
  let comb () = let s = small_ty() in
                let f = gen_tm (n-1) (fn s ty) in Comb(f,gen_tm (n-1) s) in
  if n <= 0 then atom () else
  match ty with
    Tyapp("fun",[s;t]) when R.int 8 > 0 ->
      let v = Var(gen_name(),s) in Abs(v,gen_tm (n-1) t)
  | _ -> if R.int 6 = 0 then atom () else comb ();;
let gen () =
  let ty = if R.bool () then fn (small_ty()) (fn (small_ty()) (small_ty()))
           else small_ty () in
  gen_tm (2 + R.int 4) ty;;

(* Several nested binders over a body with many variables, all of base type;
   most type instantiations and many substitutions rename here. *)
let base () = pick [a;a;b;b;c];;
let gen_dense () =
  let rec body n =
    if n = 0 then Var(gen_name(),base()) else
    let s = if n > 1 && R.int 4 = 0 then Abs(Var(gen_name(),base()),body (n-1))
            else body (n-1) in
    let t = body 0 in
    let ty = base () in
    Comb(Comb(Const("c",fn (type_of s) (fn (type_of t) ty)),s),t) in
  let rec binders n t =
    if n = 0 then t else binders (n-1) (Abs(Var(gen_name(),base()),t)) in
  binders (1 + R.int 4) (body (1 + R.int 4));;

(* Substitutions: keys may be repeated, or absent from the term; pairs may be
   trivial.  Most keys are taken from the free variables of the term. *)
let gen_list n f = List.init (R.int (n+1)) (fun _ -> f ());;
let gen_tyi () = gen_list 4 (fun () ->
  (if R.int 3 = 0 then gen_ty 2 else small_ty()), pick [a;b;c]);;
let gen_tmi tm =
  let fvs = frees tm in
  gen_list 4 (fun () ->
    let v = if fvs = [] || R.int 5 = 0 then Var(gen_name(),small_ty())
            else pick fvs in
    let t = if R.int 5 = 0 then v else gen_tm (R.int 3) (type_of v) in
    t,v);;

(* Rename some occurrences and binders, to get interesting alpha-problems. *)
let perturb tm =
  let rate = pick [3;6;12;50] in
  let nm x = if R.int rate = 0 then gen_name () else x in
  let rec go = function
      Var(x,ty) -> Var(nm x,ty)
    | Const(c,ty) -> Const(c,ty)
    | Comb(s,t) -> let s = go s in Comb(s,go t)
    | Abs(Var(x,ty),t) ->
        let y = nm x in
        if R.bool () then Abs(Var(y,ty),go t)
        else let z = variant [t] (Var(y,ty)) in
             Abs(z,go (vsubst [z,Var(x,ty)] t))
    | Abs _ -> failwith "perturb" in
  go tm;;

(* ---- Cases ---- *)

let map2 f g = List.map (fun (x,y) -> let x = f x in x,g y);;

let do_ty i ty =
  emit ["tysubst"; ptyi i; pty ty;
        pty (type_subst (map2 copy_ty copy_ty i) (copy_ty ty));
        pty (type_subst (map2 share_ty share_ty i) (share_ty ty))];;
let do_vsubst i tm =
  emit ["vsubst"; ptmi i; ptm tm;
        ptm (vsubst (map2 copy copy i) (copy tm));
        ptm (vsubst (map2 share share i) (share tm))];;
let do_inst i tm =
  let run f = try ptm (f ()) with Clash _ -> "clash" in
  emit ["inst"; ptyi i; ptm tm;
        run (fun () -> inst (map2 copy_ty copy_ty i) (copy tm));
        run (fun () -> inst (map2 share_ty share_ty i) (share tm))];;
let do_alpha s t =
  emit ["alpha"; ptm s; ptm t; pbool (alphaorder (copy s) (copy t) = 0);
        pbool (alphaorder (share s) (share t) = 0)];;

(* Hand-written cases, see README.md. *)
let fixed () =
  let v n ty = Var(n,ty) in
  let x = v "x" and y = v "y" in
  let f = Const("f",fn a (fn b a)) in
  (* Repeated key, trivial pair first: depends on sharing. *)
  do_vsubst [x a,x a; y a,x a]
    (Abs(y a,Comb(Comb(Const("g",fn a (fn a a)),y a),x a)));
  (* The new binder avoids the substituted body, not the substitution. *)
  do_vsubst [x a,y a] (Abs(x a,Comb(v "x'" (fn a a),y a)));
  do_vsubst [x a,y a] (Abs(x a,Comb(Comb(Const("g",fn a (fn a a)),v "x'" a),y a)));
  (* Clash at the binder, below it, and twice. *)
  do_inst [a,b] (Abs(x a,x b));
  do_inst [a,b] (Abs(x b,x a));
  do_inst [a,b] (Abs(x a,Abs(x b,Comb(Comb(f,x a),x b))));
  do_inst [a,b] (Abs(x b,Abs(x a,Comb(Comb(f,x a),x b))));
  do_inst [a,b] (Abs(x a,Abs(v "x'" a,Comb(Comb(f,x a),x b))));
  do_inst [a,b;a,c] (Abs(x a,Abs(x b,Abs(x c,
    Comb(Const("h",fn c a),Comb(Comb(Const("g",fn a (fn b c)),x a),x b))))));;

(* Sanity check of the generators. *)
let rec well_typed = function
    Comb(s,t) -> well_typed s && well_typed t &&
                 (match type_of s with
                    Tyapp("fun",[d;_]) -> d = type_of t | _ -> false)
  | Abs(_,t) -> well_typed t
  | _ -> true;;

let round () =
  do_ty (gen_tyi()) (gen_ty 4);
  let tm = if R.bool () then gen () else gen_dense () in
  if not (well_typed tm) then failwith "ill-typed test case";
  emit ["typeof"; ptm tm; pty (type_of tm)];
  emit ["frees"; ptm tm; plist ptm (frees tm)];
  emit ["tyvars"; ptm tm; plist pty (type_vars_in_term tm)];
  let v = Var(gen_name(),small_ty()) in
  emit ["vfree_in"; ptm v; ptm tm; pbool (vfree_in v tm)];
  let v = pick (v :: frees tm) in
  emit ["variant1"; ptm v; ptm tm; ptm (variant [tm] v)];
  let avoid = gen_list 5 (fun () -> Var(gen_name(),pick [a;b])) in
  let v = Var(gen_name(),pick [a;b]) in
  emit ["variant"; ptm v; plist ptm avoid; ptm (variant avoid v)];
  emit ["mk_eq"; ptm tm; ptm v; ptm (safe_mk_eq tm v)];
  for _ = 1 to 3 do
    do_vsubst (gen_tmi tm) tm;
    do_inst (gen_tyi()) tm
  done;
  do_alpha tm (perturb tm);
  do_alpha tm tm;;

let () =
  R.init (int_of_string Sys.argv.(1));
  fixed ();
  for _ = 1 to int_of_string Sys.argv.(2) do round () done;;
