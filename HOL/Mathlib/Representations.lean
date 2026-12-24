import HOL.Mathlib.Coding
import HOL.Mathlib.Relations

namespace HOL.Mathlib
open Export
variable {α β : Type}

-- Both functions use the same choice on the fibre and the same inhabitant
-- outside the range. Injectivity or surjectivity is not needed here.
theorem epsilon_invFun [Nonempty α] (f : α → β) (b : β) :
    (Classical.epsilon fun a => f a = b) = Function.invFun f b := by
  unfold Classical.epsilon Classical.strongIndefiniteDescription Function.invFun
  split <;> rfl

-- ind is only a carrier: the selected point and successor need not be the
-- ordinary Nat.zero and Nat.succ. The represented naturals form their orbit.
@[hol_native] theorem dest_iterate : Num.dest_num = fun n => Num.IND_SUC^[n] Num.IND_0 := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [Num.dest_num.eq_2, Function.iterate_succ_apply', ih]

@[hol_native] theorem mk_inv : Num.mk_num = Function.invFun Num.dest_num :=
  funext (epsilon_invFun _)
@[hol_native] theorem orbit (r : Individual) : Num.NUM_REP r = (r ∈ _root_.Set.range Num.dest_num) :=
  propext (Num.num_rep_iff r)

@[hol_native] theorem native_pair_pred (a : α) (b : β) :
    Pair.mk_pair α β a b = Function.curry (fun p => p = (a, b)) := by
  funext x y
  exact (Prod.mk.injEq x y a b).symm
@[hol_native] theorem pair_rep : Pair.REP_prod α β =
    fun p => Function.curry (fun q => q = p) := funext fun p => native_pair_pred p.1 p.2
@[hol_native] theorem pair_abs [Nonempty α] [Nonempty β] :
    Pair.ABS_prod α β = Function.invFun (Pair.REP_prod α β) := funext (epsilon_invFun _)

@[hol_native] theorem native_fnil [Nonempty α] :
    (Const.FNIL : ℕ → α) = Function.const ℕ (Classical.epsilon fun _ => True) := rfl

@[hol_native] theorem one_abs : One.one_ABS = fun _ => () := rfl
@[hol_native] theorem one_rep : One.one_REP = fun _ => True := rfl

end HOL.Mathlib
