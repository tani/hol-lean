import HOL.Export.Ext
/- The Lean counterparts of the constants of `bool.ml`, `class.ml` and of `ind`. -/
namespace HOL.Export

attribute [hol_unfold] All Imp ExUnique Cond Function.Injective Function.Surjective

hol_map_type "ind" := Individual

hol_map_const "T" := True using T_def
hol_map_const "/\\" := And using and_def
hol_map_const "==>" := Imp using imp_def
hol_map_const "!" := fun (A : Type) [Nonempty A] => @All A using fun (A : Type) [Nonempty A] => all_def A
hol_map_const "?" := fun (A : Type) [Nonempty A] => @Exists A
  using fun (A : Type) [Nonempty A] => ex_def A
hol_map_const "\\/" := Or using or_def
hol_map_const "F" := False using F_def
hol_map_const "~" := Not using not_def
hol_map_const "?!" := fun (A : Type) [Nonempty A] => @ExUnique A
  using fun (A : Type) [Nonempty A] => exUnique_def A
hol_map_const "@" := fun (A : Type) [Nonempty A] => @Classical.epsilon A _
hol_map_const "COND" := fun (A : Type) [Nonempty A] => @Cond A using cond_def
hol_map_const "ONE_ONE" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Function.Injective A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => oneOne_def A B
hol_map_const "ONTO" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Function.Surjective A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => onto_def A B

hol_map_axiom fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => eta_ax A B
hol_map_axiom select_ax
hol_map_axiom infinity_ax

end HOL.Export
