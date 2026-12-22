import HOL.Library.Export.Arith
/-
The types `option`, `sum`, `list` and `char` of `ind_types.ml` and `lists.ml`, and the functions on them,
correspond to `Option`, `Sum`, `List` and `UInt8` of Lean.

`define_type` makes each of these types a subset of the type `recspace` of `recspace.ml`, whose
theorems, already translated, are used here.  For every type there is a function `dest` from the
type of Lean to `recspace`, injective and with the subset as its range.  For every constant its HOL
*definition* is proved for the Lean counterpart.

Functions whose value HOL leaves open for some arguments, such as `HD` for the empty list, have no
counterpart, since nothing can be proved about the values there; `HOL/Library/Counterparts/Lemmas.lean`
has theorems about their other values.
HOL Light is by John Harrison and others; see its LICENSE.
-/
open Classical (epsilon)
namespace HOL.Export
open Num (of_unique)
local notation "CONSTR" => HOL.Const.CONSTR
local notation "BOTTOM" => HOL.Const.BOTTOM
local notation "FCONS" => HOL.Const.FCONS

/-- `tag% "HD"` is `(72, 68)`: the codes of the characters of a name, by which `new_specification`
makes each constant different. -/
elab "tag% " s:str : term => do
  let l := s.getString.toUTF8.toList.map (·.toNat)
  let l := l.map fun n => (Lean.mkNatLit n, Lean.mkConst ``Nat)
  let r := l.dropLast.foldr (init := l.getLast!) fun (n, t) (e, u) =>
    (Lean.mkApp4 (.const ``Prod.mk [0, 0]) t u n e, Lean.mkApp2 (.const ``Prod [0, 0]) t u)
  return r.1

/-! ### Type definitions -/

namespace Rep
variable {L R : Type} [Nonempty L]

/-- The function from the representing type, from that into it. -/
noncomputable def mk (dest : L → R) (r : R) : L := epsilon fun a => dest a = r

theorem mk_dest {dest : L → R} (inj : ∀ a b, dest a = dest b → a = b) (a : L) : mk dest (dest a) = a :=
  inj _ _ (Classical.epsilon_spec (p := fun b => dest b = dest a) ⟨a, rfl⟩)


theorem dest_mk {dest : L → R} {P : R → Prop} (h : ∀ r, P r ↔ ∃ a, dest a = r) (r : R) :
    P r = (dest (mk dest r) = r) :=
  propext ((h r).trans ⟨fun h => Classical.epsilon_spec h, fun h => ⟨_, h⟩⟩)
end Rep

theorem constr_inj {A : Type} [Nonempty A] {c₁ c₂ : Nat} {a₁ a₂ : A} {r₁ r₂ : Nat → HOL.Types.recspace A}
    (h : CONSTR c₁ a₁ r₁ = CONSTR c₂ a₂ r₂) : c₁ = c₂ ∧ a₁ = a₂ ∧ r₁ = r₂ :=
  (HOL.Native.CONSTR_INJ ..).mp h

theorem fcons_def {A : Type} [Nonempty A] :
    (∀ (a : A) (f : Nat → A), FCONS a f 0 = a) ∧ ∀ (a : A) (f : Nat → A) n, FCONS a f (n + 1) = f n :=
  HOL.Native.FCONS

/-! ### `option` -/

namespace Opt
variable (A : Type) [Nonempty A]

noncomputable def dest : Option A → HOL.Types.recspace A
  | none => CONSTR 0 (epsilon fun _ => True) fun _ => BOTTOM
  | some a => CONSTR 1 a fun _ => BOTTOM
noncomputable def mk : HOL.Types.recspace A → Option A := Rep.mk (dest A)

theorem inj : ∀ a b, dest A a = dest A b → a = b
  | none, none, _ => rfl
  | none, some _, h => absurd (constr_inj h).1 (by decide)
  | some _, none, h => absurd (constr_inj h).1 (by decide)
  | some _, some _, h => congrArg some (constr_inj h).2.1

theorem mk_dest (a : Option A) : mk A (dest A a) = a := Rep.mk_dest (inj A) a

theorem range (r : HOL.Types.recspace A) :
    (∀ R : HOL.Types.recspace A → Prop, (∀ a, ((a = CONSTR 0 (epsilon fun _ => True) fun _ => BOTTOM) ∨
      ∃ x, a = CONSTR 1 x fun _ => BOTTOM) → R a) → R r) ↔ ∃ a, dest A a = r := by
  constructor
  · intro h
    refine h (fun r => ∃ a, dest A a = r) fun r hr => ?_
    rcases hr with rfl | ⟨x, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some x, rfl⟩
  · rintro ⟨_ | x, rfl⟩ R hR
    · exact hR _ (.inl rfl)
    · exact hR _ (.inr ⟨x, rfl⟩)
end Opt

hol_map_type "option" := fun (A : Type) [Nonempty A] => Option A
hol_map_const "_mk_option" := fun (A : Type) [Nonempty A] => Opt.mk A
  using fun (A : Type) [Nonempty A] => Opt.mk_dest A
hol_map_const "_dest_option" := fun (A : Type) [Nonempty A] => Opt.dest A
  using fun (A : Type) [Nonempty A] => Rep.dest_mk (Opt.range A)
hol_map_const "NONE" := fun (A : Type) [Nonempty A] => @none A
  using fun (A : Type) [Nonempty A] => (Opt.mk_dest A none).symm
hol_map_const "SOME" := fun (A : Type) [Nonempty A] => @some A
  using fun (A : Type) [Nonempty A] => funext fun a => (Opt.mk_dest A (some a)).symm

/-! ### `sum` -/

namespace Sm
variable (A B : Type) [Nonempty A] [Nonempty B]

noncomputable def dest : A ⊕ B → HOL.Types.recspace (A × B)
  | .inl a => CONSTR 0 (a, epsilon fun _ => True) fun _ => BOTTOM
  | .inr b => CONSTR 1 (epsilon fun _ => True, b) fun _ => BOTTOM
noncomputable def mk : HOL.Types.recspace (A × B) → A ⊕ B := Rep.mk (dest A B)

theorem inj : ∀ a b, dest A B a = dest A B b → a = b
  | .inl _, .inl _, h => congrArg _ (Prod.mk.inj (constr_inj h).2.1).1
  | .inl _, .inr _, h => absurd (constr_inj h).1 (by decide)
  | .inr _, .inl _, h => absurd (constr_inj h).1 (by decide)
  | .inr _, .inr _, h => congrArg _ (Prod.mk.inj (constr_inj h).2.1).2

theorem mk_dest (a : A ⊕ B) : mk A B (dest A B a) = a := Rep.mk_dest (inj A B) a

theorem range (r : HOL.Types.recspace (A × B)) :
    (∀ R : HOL.Types.recspace (A × B) → Prop,
      (∀ a, ((∃ x, a = CONSTR 0 (x, epsilon fun _ => True) fun _ => BOTTOM) ∨
      ∃ x, a = CONSTR 1 (epsilon fun _ => True, x) fun _ => BOTTOM) → R a) → R r) ↔ ∃ a, dest A B a = r := by
  constructor
  · intro h
    refine h (fun r => ∃ a, dest A B a = r) fun r hr => ?_
    rcases hr with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr x, rfl⟩
  · rintro ⟨x | x, rfl⟩ R hR
    · exact hR _ (.inl ⟨x, rfl⟩)
    · exact hR _ (.inr ⟨x, rfl⟩)
end Sm

hol_map_type "sum" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => A ⊕ B
hol_map_const "_mk_sum" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Sm.mk A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Sm.mk_dest A B
hol_map_const "_dest_sum" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Sm.dest A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Rep.dest_mk (Sm.range A B)
hol_map_const "INL" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Sum.inl A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] =>
    funext fun a => (Sm.mk_dest A B (.inl a)).symm
hol_map_const "INR" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Sum.inr A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] =>
    funext fun b => (Sm.mk_dest A B (.inr b)).symm

/-! ### `list` -/

namespace Lst
variable (A : Type) [Nonempty A]

noncomputable def dest : List A → HOL.Types.recspace A
  | [] => CONSTR 0 (epsilon fun _ => True) fun _ => BOTTOM
  | a :: l => CONSTR 1 a (FCONS (dest l) fun _ => BOTTOM)
noncomputable def mk : HOL.Types.recspace A → List A := Rep.mk (dest A)

theorem inj : ∀ a b, dest A a = dest A b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => absurd (constr_inj h).1 (by decide)
  | _ :: _, [], h => absurd (constr_inj h).1 (by decide)
  | a :: l, b :: m, h => by
    obtain ⟨_, h₁, h₂⟩ := constr_inj h
    have h₃ := congrFun h₂ 0
    rw [fcons_def.1, fcons_def.1] at h₃
    rw [h₁, inj l m h₃]

theorem mk_dest (a : List A) : mk A (dest A a) = a := Rep.mk_dest (inj A) a

theorem range (r : HOL.Types.recspace A) :
    (∀ R : HOL.Types.recspace A → Prop, (∀ a, ((a = CONSTR 0 (epsilon fun _ => True) fun _ => BOTTOM) ∨
      ∃ x l, a = CONSTR 1 x (FCONS l fun _ => BOTTOM) ∧ R l) → R a) → R r) ↔ ∃ a, dest A a = r := by
  constructor
  · intro h
    refine h (fun r => ∃ a, dest A a = r) fun r hr => ?_
    rcases hr with rfl | ⟨x, _, rfl, l, rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨x :: l, rfl⟩
  · rintro ⟨l, rfl⟩ R hR
    induction l with
    | nil => exact hR _ (.inl rfl)
    | cons x l ih => exact hR _ (.inr ⟨x, _, rfl, ih⟩)
theorem cons_def : @List.cons A = fun x l => mk A (CONSTR 1 x (FCONS (dest A l) fun _ => BOTTOM)) :=
  funext fun x => funext fun l => (mk_dest A (x :: l)).symm
end Lst

hol_map_type "list" := fun (A : Type) [Nonempty A] => List A
hol_map_const "_mk_list" := fun (A : Type) [Nonempty A] => Lst.mk A
  using fun (A : Type) [Nonempty A] => Lst.mk_dest A
hol_map_const "_dest_list" := fun (A : Type) [Nonempty A] => Lst.dest A
  using fun (A : Type) [Nonempty A] => Rep.dest_mk (Lst.range A)
hol_map_const "NIL" := fun (A : Type) [Nonempty A] => @List.nil A
  using fun (A : Type) [Nonempty A] => (Lst.mk_dest A []).symm
hol_map_const "CONS" := fun (A : Type) [Nonempty A] => @List.cons A
  using fun (A : Type) [Nonempty A] => Lst.cons_def A

/-! ### Functions on lists

The definitions by recursion determine the functions. -/

namespace Lst
variable {A B : Type}

/-- Prove that a function on lists satisfying the equations `h` is the right one. -/
local macro "list_unique" l:ident h:ident : tactic => `(tactic|
  (induction $l:ident with
    | nil => simp [($h).1]
    | cons a l ih => simp [($h).2, ih]))

theorem append_def : (fun l m : List A => l ++ m) = epsilon (fun f : Nat × Nat × Nat × Nat × Nat × Nat → List A → List A → List A =>
    ∀ t, (∀ l, f t [] l = l) ∧ ∀ h (t' l : List A), f t (h :: t') l = h :: f t t' l) (tag% "APPEND") :=
  of_unique (P := fun f : List A → List A → List A => (∀ l, f [] l = l) ∧ ∀ h t l, f (h :: t) l = h :: f t l)
    ⟨fun _ => rfl, fun _ _ _ => rfl⟩
    (fun g h => funext fun l => funext fun m => by list_unique l h) _

theorem reverse_def : @List.reverse A = epsilon (fun f : Nat × Nat × Nat × Nat × Nat × Nat × Nat → List A → List A =>
    ∀ t, f t [] = [] ∧ ∀ (l : List A) x, f t (x :: l) = f t l ++ [x]) (tag% "REVERSE") :=
  of_unique (P := fun f : List A → List A => f [] = [] ∧ ∀ l x, f (x :: l) = f l ++ [x])
    ⟨rfl, fun _ _ => List.reverse_cons⟩ (fun g h => funext fun l => by list_unique l h) _

theorem length_def : @List.length A = epsilon (fun f : Nat × Nat × Nat × Nat × Nat × Nat → List A → Nat =>
    ∀ t, f t [] = 0 ∧ ∀ x (l : List A), f t (x :: l) = f t l + 1) (tag% "LENGTH") :=
  of_unique (P := fun f : List A → Nat => f [] = 0 ∧ ∀ x l, f (x :: l) = f l + 1)
    ⟨rfl, fun _ _ => rfl⟩ (fun g h => funext fun l => by list_unique l h) _

theorem map_def : @List.map A B = epsilon (fun f : Nat × Nat × Nat → (A → B) → List A → List B =>
    ∀ t, (∀ g, f t g [] = []) ∧ ∀ g x l, f t g (x :: l) = g x :: f t g l) (tag% "MAP") :=
  of_unique (P := fun f : (A → B) → List A → List B => (∀ g, f g [] = []) ∧ ∀ g x l, f g (x :: l) = g x :: f g l)
    ⟨fun _ => rfl, fun _ _ _ => rfl⟩ (fun g h => funext fun k => funext fun l => by list_unique l h) _

theorem butlast_def : @List.dropLast A = epsilon (fun f : Nat × Nat × Nat × Nat × Nat × Nat × Nat → List A → List A =>
    ∀ t, f t [] = [] ∧ ∀ x (l : List A), f t (x :: l) = Cond (l = []) [] (x :: f t l)) (tag% "BUTLAST") :=
  of_unique (P := fun f : List A → List A => f [] = [] ∧ ∀ x l, f (x :: l) = Cond (l = []) [] (x :: f l))
    ⟨rfl, fun x l => by cases l <;> simp [Cond]⟩ (fun g h => funext fun l => by
      induction l with
      | nil => exact h.1
      | cons a l ih => rw [h.2, ih]; cases l <;> simp [Cond]) _

theorem replicate_def : (fun n (x : A) => List.replicate n x) = epsilon
    (fun f : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → Nat → A → List A =>
    ∀ t, (∀ x, f t 0 x = []) ∧ ∀ n x, f t (n + 1) x = x :: f t n x) (tag% "REPLICATE") :=
  of_unique (P := fun f : Nat → A → List A => (∀ x, f 0 x = []) ∧ ∀ n x, f (n + 1) x = x :: f n x)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ (fun g h => funext fun n => funext fun x => by
      induction n with
      | zero => exact h.1 x
      | succ n ih => rw [h.2, ih]; rfl) _

theorem null_def : (fun l : List A => l = []) = epsilon (fun f : Nat × Nat × Nat × Nat → List A → Prop =>
    ∀ t, (f t [] ↔ True) ∧ ∀ x l, f t (x :: l) ↔ False) (tag% "NULL") :=
  of_unique (P := fun f : List A → Prop => (f [] ↔ True) ∧ ∀ x l, f (x :: l) ↔ False)
    ⟨by simp, by simp⟩ (fun g h => funext fun l => by
      cases l with
      | nil => simp [h.1]
      | cons x l => simp [h.2]) _

theorem all_def : (fun (P : A → Prop) l => ∀ x ∈ l, P x) = epsilon
    (fun f : Nat × Nat × Nat → (A → Prop) → List A → Prop =>
    ∀ t, (∀ P, f t P [] ↔ True) ∧ ∀ x P l, f t P (x :: l) ↔ P x ∧ f t P l) (tag% "ALL") :=
  of_unique (P := fun f : (A → Prop) → List A → Prop => (∀ P, f P [] ↔ True) ∧ ∀ x P l, f P (x :: l) ↔ P x ∧ f P l)
    ⟨by simp, by simp⟩ (fun g h => funext fun P => funext fun l => by list_unique l h) _

theorem ex_def : (fun (P : A → Prop) l => ∃ x, x ∈ l ∧ P x) = epsilon
    (fun f : Nat × Nat → (A → Prop) → List A → Prop =>
    ∀ t, (∀ P, f t P [] ↔ False) ∧ ∀ x P l, f t P (x :: l) ↔ P x ∨ f t P l) (tag% "EX") :=
  of_unique (P := fun f : (A → Prop) → List A → Prop => (∀ P, f P [] ↔ False) ∧ ∀ x P l, f P (x :: l) ↔ P x ∨ f P l)
    ⟨by simp, by simp⟩ (fun g h => funext fun P => funext fun l => by list_unique l h) _

theorem itlist_def [Nonempty B] : (fun (f : A → B → B) l b => List.foldr f b l) = epsilon
    (fun g : Nat × Nat × Nat × Nat × Nat × Nat → (A → B → B) → List A → B → B =>
    ∀ t, (∀ f b, g t f [] b = b) ∧ ∀ x f l b, g t f (x :: l) b = f x (g t f l b)) (tag% "ITLIST") :=
  of_unique (P := fun g : (A → B → B) → List A → B → B =>
      (∀ f b, g f [] b = b) ∧ ∀ x f l b, g f (x :: l) b = f x (g f l b))
    ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    (fun g h => funext fun f => funext fun l => funext fun b => by list_unique l h) _

theorem mem_def : (fun (x : A) l => x ∈ l) = epsilon (fun f : Nat × Nat × Nat → A → List A → Prop =>
    ∀ t, (∀ x, f t x [] ↔ False) ∧ ∀ y x l, f t x (y :: l) ↔ x = y ∨ f t x l) (tag% "MEM") :=
  of_unique (P := fun f : A → List A → Prop => (∀ x, f x [] ↔ False) ∧ ∀ y x l, f x (y :: l) ↔ x = y ∨ f x l)
    ⟨by simp, by simp⟩ (fun g h => funext fun x => funext fun l => by list_unique l h) _

theorem filter_def : @filter A = epsilon
    (fun f : Nat × Nat × Nat × Nat × Nat × Nat → (A → Prop) → List A → List A =>
    ∀ t, (∀ P, f t P [] = []) ∧ ∀ x P l, f t P (x :: l) = Cond (P x) (x :: f t P l) (f t P l)) (tag% "FILTER") :=
  have h₂ (x : A) (P : A → Prop) (l : List A) : filter P (x :: l) = Cond (P x) (x :: filter P l) (filter P l) := by
    unfold filter Cond; by_cases h : P x <;> simp [h]
  of_unique (P := fun f : (A → Prop) → List A → List A =>
      (∀ P, f P [] = []) ∧ ∀ x P l, f P (x :: l) = Cond (P x) (x :: f P l) (f P l))
    ⟨fun _ => rfl, h₂⟩ (fun g h => funext fun P => funext fun l => by
      induction l with
      | nil => exact h.1 P
      | cons x l ih => rw [h.2, ih, h₂]) _

theorem allpairs_def : (fun (P : A → B → Prop) l m => ∀ x ∈ l, ∀ y ∈ m, P x y) = epsilon
    (fun f : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → (A → B → Prop) → List A → List B → Prop =>
    ∀ t, (∀ P m, f t P [] m ↔ True) ∧ ∀ x P l m, f t P (x :: l) m ↔ (∀ y ∈ m, P x y) ∧ f t P l m)
    (tag% "ALLPAIRS") :=
  of_unique (P := fun f : (A → B → Prop) → List A → List B → Prop =>
      (∀ P m, f P [] m ↔ True) ∧ ∀ x P l m, f P (x :: l) m ↔ (∀ y ∈ m, P x y) ∧ f P l m)
    ⟨by simp, by simp⟩ (fun g h => funext fun P => funext fun l => funext fun m => by list_unique l h) _

theorem pairwise_def : @List.Pairwise A = epsilon
    (fun f : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → (A → A → Prop) → List A → Prop =>
    ∀ t, (∀ r, f t r [] ↔ True) ∧ ∀ x r l, f t r (x :: l) ↔ (∀ y ∈ l, r x y) ∧ f t r l) (tag% "PAIRWISE") :=
  of_unique (P := fun f : (A → A → Prop) → List A → Prop =>
      (∀ r, f r [] ↔ True) ∧ ∀ x r l, f r (x :: l) ↔ (∀ y ∈ l, r x y) ∧ f r l)
    ⟨by simp, by simp⟩ (fun g h => funext fun r => funext fun l => by list_unique l h) _

theorem list_of_seq_def : (fun (s : Nat → A) n => (List.range n).map s) = epsilon
    (fun f : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → (Nat → A) → Nat → List A =>
    ∀ t, (∀ s, f t s 0 = []) ∧ ∀ s n, f t s (n + 1) = f t s n ++ [s n]) (tag% "list_of_seq") :=
  of_unique (P := fun f : (Nat → A) → Nat → List A => (∀ s, f s 0 = []) ∧ ∀ s n, f s (n + 1) = f s n ++ [s n])
    ⟨fun _ => rfl, fun _ _ => by simp [List.range_succ]⟩ (fun g h => funext fun s => funext fun n => by
      induction n with
      | zero => simp [h.1]
      | succ n ih => simp [h.2, ih, List.range_succ]) _

end Lst

hol_map_const "APPEND" := fun (A : Type) [Nonempty A] => fun l m : List A => l ++ m
  using fun (A : Type) [Nonempty A] => @Lst.append_def A
hol_map_const "REVERSE" := fun (A : Type) [Nonempty A] => @List.reverse A
  using fun (A : Type) [Nonempty A] => @Lst.reverse_def A
hol_map_const "LENGTH" := fun (A : Type) [Nonempty A] => @List.length A
  using fun (A : Type) [Nonempty A] => @Lst.length_def A
hol_map_const "MAP" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @List.map A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Lst.map_def A B
hol_map_const "BUTLAST" := fun (A : Type) [Nonempty A] => @List.dropLast A
  using fun (A : Type) [Nonempty A] => @Lst.butlast_def A
hol_map_const "REPLICATE" := fun (A : Type) [Nonempty A] => fun n (x : A) => List.replicate n x
  using fun (A : Type) [Nonempty A] => @Lst.replicate_def A
hol_map_const "NULL" := fun (A : Type) [Nonempty A] => fun l : List A => l = []
  using fun (A : Type) [Nonempty A] => @Lst.null_def A
hol_map_const "ALL" := fun (A : Type) [Nonempty A] => fun (P : A → Prop) (l : List A) => ∀ x ∈ l, P x
  using fun (A : Type) [Nonempty A] => @Lst.all_def A
hol_map_const "EX" := fun (A : Type) [Nonempty A] => fun (P : A → Prop) (l : List A) => ∃ x, x ∈ l ∧ P x
  using fun (A : Type) [Nonempty A] => @Lst.ex_def A
hol_map_const "ITLIST" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] =>
    fun (f : A → B → B) l b => List.foldr f b l
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Lst.itlist_def A B _
hol_map_const "MEM" := fun (A : Type) [Nonempty A] => fun (x : A) (l : List A) => x ∈ l
  using fun (A : Type) [Nonempty A] => @Lst.mem_def A
hol_map_const "FILTER" := fun (A : Type) [Nonempty A] => @filter A
  using fun (A : Type) [Nonempty A] => @Lst.filter_def A
hol_map_const "ALLPAIRS" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] =>
    fun (P : A → B → Prop) (l : List A) (m : List B) => ∀ x ∈ l, ∀ y ∈ m, P x y
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Lst.allpairs_def A B
hol_map_const "PAIRWISE" := fun (A : Type) [Nonempty A] => @List.Pairwise A
  using fun (A : Type) [Nonempty A] => @Lst.pairwise_def A
hol_map_const "list_of_seq" := fun (A : Type) [Nonempty A] => fun (s : Nat → A) n => (List.range n).map s
  using fun (A : Type) [Nonempty A] => @Lst.list_of_seq_def A

/-! ### Characters

A character of HOL Light is a byte, given by its eight bits, the most significant one first. -/

/-- The byte with the given bits, `ASCII` in HOL Light. -/
noncomputable def byte (b₇ b₆ b₅ b₄ b₃ b₂ b₁ b₀ : Prop) : UInt8 :=
  .ofNat (Cond b₇ 128 0 + Cond b₆ 64 0 + Cond b₅ 32 0 + Cond b₄ 16 0 + Cond b₃ 8 0 + Cond b₂ 4 0 +
    Cond b₁ 2 0 + Cond b₀ 1 0)

namespace Chr
/-- The bits of a byte. -/
def bits (c : UInt8) : Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop :=
  let b (k : Nat) : Prop := c.toNat / k % 2 = 1
  (b 128, b 64, b 32, b 16, b 8, b 4, b 2, b 1)
noncomputable def dest (c : UInt8) : HOL.Types.recspace (Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop) :=
  CONSTR 0 (bits c) fun _ => BOTTOM
noncomputable def mk : HOL.Types.recspace (Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop) → UInt8 := Rep.mk dest

theorem eq_sum (n : Nat) (h : n < 256) : n = 128 * (n / 128 % 2) + 64 * (n / 64 % 2) + 32 * (n / 32 % 2) +
    16 * (n / 16 % 2) + 8 * (n / 8 % 2) + 4 * (n / 4 % 2) + 2 * (n / 2 % 2) + n / 1 % 2 := by omega

theorem bits_inj (a b : UInt8) (h : bits a = bits b) : a = b := by
  have bit {m n : Nat} (h : m % 2 = 1 ↔ n % 2 = 1) : m % 2 = n % 2 := by omega
  simp only [bits, Prod.mk.injEq, eq_iff_iff] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  apply UInt8.toNat_inj.mp
  rw [eq_sum _ a.toNat_lt, eq_sum _ b.toNat_lt, bit h₁, bit h₂, bit h₃, bit h₄, bit h₅, bit h₆, bit h₇, bit h₈]

theorem bits_byte (b₇ b₆ b₅ b₄ b₃ b₂ b₁ b₀ : Prop) :
    bits (byte b₇ b₆ b₅ b₄ b₃ b₂ b₁ b₀) = (b₇, b₆, b₅, b₄, b₃, b₂, b₁, b₀) := by
  have c (p : Prop) (k : Nat) : ∃ i, Cond p k 0 = k * i ∧ i < 2 ∧ (i = 1 ↔ p) := by
    by_cases h : p
    · exact ⟨1, by simp [Cond, h], by decide, by simp [h]⟩
    · exact ⟨0, by simp [Cond, h], by decide, by simp [h]⟩
  obtain ⟨i₇, e₇, l₇, h₇⟩ := c b₇ 128
  obtain ⟨i₆, e₆, l₆, h₆⟩ := c b₆ 64
  obtain ⟨i₅, e₅, l₅, h₅⟩ := c b₅ 32
  obtain ⟨i₄, e₄, l₄, h₄⟩ := c b₄ 16
  obtain ⟨i₃, e₃, l₃, h₃⟩ := c b₃ 8
  obtain ⟨i₂, e₂, l₂, h₂⟩ := c b₂ 4
  obtain ⟨i₁, e₁, l₁, h₁⟩ := c b₁ 2
  obtain ⟨i₀, e₀, l₀, h₀⟩ := c b₀ 1
  simp only [byte, bits, e₇, e₆, e₅, e₄, e₃, e₂, e₁, e₀, UInt8.toNat_ofNat', Prod.mk.injEq, eq_iff_iff]
  simp only [← h₇, ← h₆, ← h₅, ← h₄, ← h₃, ← h₂, ← h₁, ← h₀]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mk_dest (a : UInt8) : mk (dest a) = a :=
  Rep.mk_dest (fun a b h => bits_inj a b (constr_inj h).2.1) a

theorem range (r : HOL.Types.recspace (Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop)) :
    (∀ R : HOL.Types.recspace _ → Prop, (∀ a, (∃ a0 a1 a2 a3 a4 a5 a6 a7,
      a = CONSTR 0 (a0, a1, a2, a3, a4, a5, a6, a7) fun _ => BOTTOM) → R a) → R r) ↔ ∃ a, dest a = r := by
  constructor
  · intro h
    refine h (fun r => ∃ a, dest a = r) fun r ⟨a0, a1, a2, a3, a4, a5, a6, a7, hr⟩ => ?_
    exact ⟨byte a0 a1 a2 a3 a4 a5 a6 a7, by rw [hr, dest, bits_byte]⟩
  · rintro ⟨c, rfl⟩ R hR
    exact hR _ ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem byte_def : byte = fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    mk (CONSTR 0 (a0, a1, a2, a3, a4, a5, a6, a7) fun _ => BOTTOM) := by
  funext a0 a1 a2 a3 a4 a5 a6 a7
  rw [← mk_dest (byte a0 a1 a2 a3 a4 a5 a6 a7), dest, bits_byte]
end Chr

hol_map_type "char" := UInt8
hol_map_const "_mk_char" := Chr.mk using Chr.mk_dest
hol_map_const "_dest_char" := Chr.dest using Rep.dest_mk Chr.range
hol_map_const "_ASCII" := byte using Chr.byte_def
hol_map_const "ASCII" := byte using (rfl : byte = byte)

end HOL.Export

set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "dist"
