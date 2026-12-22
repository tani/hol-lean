let mes ths tm =
  let th = MESON ths tm in
  stmt th ^ " " ^ string_of_int(!Meson.inferences);;
(* the same with Brand's transformation, and with depth bounds *)
let mesb ths tm = meson_brand := true;
  let r = try mes ths tm with Failure s -> "failure " ^ s in meson_brand := false; r;;
let mesd ths tm = meson_depth := true;
  let r = try mes ths tm with Failure s -> "failure " ^ s in meson_depth := false; r;;
