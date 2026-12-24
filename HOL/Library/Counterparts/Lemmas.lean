import HOL.Library.Export.Cart
/-
The value of `ITSET` on finite sets. List operations are handled in `HOL.Mathlib.ListOps`.
HOL Light is by John Harrison and others; see its LICENSE.
-/
namespace HOL
local notation "ITSET" => HOL.Const.ITSET
variable {A B : Type} [Nonempty A] [Nonempty B]

namespace Set

theorem ITSET_eq {f : A → B → B} (comm : ∀ x y z, f x (f y z) = f y (f x z)) (b : B) {s : A → Prop}
    (h : Finite s) : ITSET f s b = (elems s).foldr f b := itset_unique comm b h

end Set

end HOL
