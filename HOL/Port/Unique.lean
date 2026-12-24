/-
Any two complete ordered fields are isomorphic, in exactly one way.

This is what lets a type of reals from elsewhere take the place of the reals constructed in `realax.ml`; see
`HOL/Port/Real.lean`.  Nothing here depends on HOL Light.  The fields are given by the classes of Lean's core
library, so that `grind` can calculate in them.
-/
namespace HOL.Port.Unique
open Lean.Grind Std
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false

/-- Nonempty bounded sets have a least upper bound. -/
def Complete (K : Type) [LE K] : Prop :=
  ∀ S : K → Prop, (∃ x, S x) → (∃ M, ∀ x, S x → x ≤ M) → ∃ M, (∀ x, S x → x ≤ M) ∧ ∀ M', (∀ x, S x → x ≤ M') → M ≤ M'

section one
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem cast_succ (n : Nat) : ((n + 1 : Nat) : K) = (n : K) + 1 := Semiring.natCast_succ n
theorem cast_zero : ((0 : Nat) : K) = 0 := Semiring.natCast_zero
theorem cast_one : ((1 : Nat) : K) = 1 := by rw [cast_succ, cast_zero]; grind
theorem cast_nonneg (n : Nat) : (0 : K) ≤ n := by
  induction n with
  | zero => rw [cast_zero]; grind
  | succ n ih => rw [cast_succ]; grind
theorem cast_le {m n : Nat} (h : m ≤ n) : (m : K) ≤ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := cast_nonneg (K := K) k
  rw [Semiring.natCast_add]; grind

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have := OrderedRing.mul_lt_mul_of_pos_left hb ha
  grind
theorem inv_pos {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  rcases (inferInstance : IsLinearOrder K).le_total a⁻¹ 0 with h | h
  · have h1 : a * a⁻¹ = 1 := by grind
    rcases Classical.em (a⁻¹ = 0) with h0 | h0
    · grind
    · have := mul_pos (a := a) (b := -a⁻¹) ha (by grind)
      grind
  · rcases Classical.em (a⁻¹ = 0) with h0 | h0
    · have h1 : a * a⁻¹ = 1 := by grind
      grind
    · grind

theorem archimedes (hK : Complete K) (x : K) : ∃ n : Nat, x < n := by
  refine Classical.byContradiction fun h => ?_
  have h' : ∀ n : Nat, (n : K) ≤ x := fun n => by have := fun h1 => h ⟨n, h1⟩; grind
  obtain ⟨M, h1, h2⟩ := hK (fun y => ∃ n : Nat, y = n) ⟨_, 0, rfl⟩ ⟨x, by rintro _ ⟨n, rfl⟩; exact h' n⟩
  have := h2 (M - 1) (by
    rintro _ ⟨n, rfl⟩
    have := h1 _ ⟨n + 1, rfl⟩
    rw [cast_succ] at this; grind)
  grind

/-- Two numbers that differ by a bounded amount in all their multiples are equal. -/
theorem eq_of_close (hK : Complete K) {x y : K} (c : K) (h : ∀ n : Nat, (n : K) * x ≤ n * y + c)
    (h' : ∀ n : Nat, (n : K) * y ≤ n * x + c) : x = y := by
  have key : ∀ {x y : K}, (∀ n : Nat, (n : K) * x ≤ n * y + c) → ¬ y < x := by
    intro x y h hlt
    obtain ⟨n, hn⟩ := archimedes hK (c * (x - y)⁻¹)
    have hp : 0 < x - y := by grind
    have h1 := OrderedRing.mul_lt_mul_of_pos_right hn hp
    have h2 : c * (x - y)⁻¹ * (x - y) = c := by grind
    have := h n
    grind
  have := key h; have := key h'; grind

/-- The difference of two natural numbers -/
def dif (a b : Nat) : K := (a : K) - b

theorem floor (hK : Complete K) (x : K) : ∃ a b : Nat, (dif a b : K) < x ∧ x ≤ dif a b + 1 := by
  obtain ⟨b, hb⟩ := archimedes hK (-x)
  obtain ⟨m, hm⟩ := archimedes hK (x + b)
  -- the least `m` with `x + b ≤ m`
  have : ∀ m : Nat, x + b ≤ m → ∃ a : Nat, (a : K) < x + b ∧ x + b ≤ a + 1 := by
    intro m
    induction m with
    | zero => intro h; rw [cast_zero] at h; grind
    | succ m ih =>
      intro h; rw [cast_succ] at h
      rcases Classical.em (x + b ≤ (m : K)) with h1 | h1
      · exact ih h1
      · exact ⟨m, by grind, h⟩
  obtain ⟨a, h1, h2⟩ := this m (by grind)
  exact ⟨a, b, by unfold dif; grind, by unfold dif; grind⟩

theorem dif_lt {a b a' b' : Nat} : (dif a b : K) < dif a' b' ↔ a + b' < a' + b := by
  have e : (dif a b : K) < dif a' b' ↔ ((a + b' : Nat) : K) < (a' + b : Nat) := by
    unfold dif; rw [Semiring.natCast_add, Semiring.natCast_add]; constructor <;> intro h <;> grind
  rw [e]
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have := cast_le (K := K) (Nat.le_of_not_lt hn)
    grind
  · intro h
    have := cast_le (K := K) (Nat.succ_le_of_lt h)
    rw [cast_succ] at this; grind
end one

section two
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {L : Type} [Field L] [LE L] [LT L] [IsLinearOrder L] [LawfulOrderLT L] [OrderedRing L]

/-- The same fractions are below `x` and below `y`. -/
def Same (x : K) (y : L) : Prop := ∀ n a b : Nat, (dif a b : K) < n * x ↔ (dif a b : L) < n * y

theorem Same.symm {x : K} {y : L} (h : Same x y) : Same y x := fun n a b => (h n a b).symm

theorem Same.unique (hL : Complete L) {x : K} {y z : L} (h : Same x y) (h' : Same x z) : y = z := by
  have key : ∀ {y z : L}, Same x y → Same x z → ∀ n : Nat, (n : L) * y ≤ n * z + 1 := by
    intro y z h h' n
    obtain ⟨a, b, h1, h2⟩ := floor hL (n * y)
    have := (h' n a b).1 ((h n a b).2 h1)
    grind
  exact eq_of_close hL 1 (key h h') (key h' h)

theorem Same.add (hK : Complete K) (hL : Complete L) {x x' : K} {y y' z : L} (h : Same x y) (h' : Same x' y')
    (hz : Same (x + x') z) : z = y + y' := by
  have key : ∀ n : Nat, (n : L) * z ≤ n * (y + y') + 2 ∧ (n : L) * (y + y') ≤ n * z + 2 := by
    intro n
    obtain ⟨a, b, h1, h2⟩ := floor hK (n * x)
    obtain ⟨a', b', h1', h2'⟩ := floor hK (n * x')
    have g1 := (h n a b).1 h1
    have g1' := (h' n a' b').1 h1'
    have g2 := mt (h n (a + 1) b).2 (by unfold dif at *; rw [cast_succ]; grind)
    have g2' := mt (h' n (a' + 1) b').2 (by unfold dif at *; rw [cast_succ]; grind)
    have k1 := (hz n (a + a') (b + b')).1 (by
      unfold dif at *; rw [Semiring.natCast_add, Semiring.natCast_add]; grind)
    have k2 := mt (hz n (a + a' + 2) (b + b')).2 (by
      unfold dif at *
      rw [Semiring.natCast_add, Semiring.natCast_add, Semiring.natCast_add, cast_succ, cast_one]; grind)
    unfold dif at *
    rw [cast_succ] at g2 g2'
    rw [Semiring.natCast_add, Semiring.natCast_add] at k1 k2
    rw [Semiring.natCast_add, cast_succ, cast_one] at k2
    constructor <;> grind
  exact eq_of_close hL 2 (fun n => (key n).1) (fun n => (key n).2)

theorem Same.one : Same (1 : K) (1 : L) := by
  intro n a b
  have h1 : ((n : K) * 1) = dif n 0 := by unfold dif; rw [cast_zero]; grind
  have h2 : ((n : L) * 1) = dif n 0 := by unfold dif; rw [cast_zero]; grind
  rw [h1, h2, dif_lt, dif_lt]

theorem Same.le (hK : Complete K) {x x' : K} {y y' : L} (h : Same x y) (h' : Same x' y') (hl : y ≤ y') : x ≤ x' := by
  refine Classical.byContradiction fun hn => ?_
  have hn : x' < x := by grind
  -- a fraction between them
  have : x = x' := by
    refine eq_of_close hK 1 (fun n => ?_) (fun n => ?_)
    · obtain ⟨a, b, h1, h2⟩ := floor hK (n * x)
      have g := (h n a b).1 h1
      have : (n : L) * y ≤ n * y' := OrderedRing.mul_le_mul_of_nonneg_left hl (cast_nonneg n)
      have := (h' n a b).2 (by grind)
      grind
    · have : (n : K) * x' ≤ n * x := OrderedRing.mul_le_mul_of_nonneg_left (by grind) (cast_nonneg n)
      grind
  grind

theorem cast_inv {n : Nat} (hn : 0 < n) : (0 : L) < (n : L) := by
  have := cast_le (K := L) (Nat.succ_le_of_lt hn)
  rw [cast_succ, cast_zero] at this; grind

theorem lt_iff_div {n : Nat} (hn : 0 < n) (a y : L) : a < n * y ↔ a * (n : L)⁻¹ < y := by
  have h0 := cast_inv (L := L) hn
  constructor <;> intro h
  · have := OrderedRing.mul_lt_mul_of_pos_right h (inv_pos h0); grind
  · have := OrderedRing.mul_lt_mul_of_pos_right h h0; grind

theorem dif_mul (a b n : Nat) : (dif a b : L) * n = dif (a * n) (b * n) := by
  unfold dif; rw [Semiring.natCast_mul, Semiring.natCast_mul]; grind

/-- Fractions are compared in the same way in both fields. -/
theorem frac_lt {n m : Nat} (hn : 0 < n) (hm : 0 < m) (a b c d : Nat) :
    (dif a b : L) * (n : L)⁻¹ < dif c d * (m : L)⁻¹ ↔ a * m + d * n < c * n + b * m := by
  have hn := cast_inv (L := L) hn
  have hm := cast_inv (L := L) hm
  rw [← dif_lt (K := L), ← dif_mul, ← dif_mul]
  constructor <;> intro h
  · have := OrderedRing.mul_lt_mul_of_pos_right h (mul_pos hn hm)
    grind
  · have := OrderedRing.mul_lt_mul_of_pos_right h (mul_pos (inv_pos hn) (inv_pos hm))
    grind

theorem exists_same (hK : Complete K) (hL : Complete L) (x : K) : ∃ y : L, Same x y := by
  -- fractions below `x`, in `L`
  let S : L → Prop := fun s => ∃ n a b : Nat, 0 < n ∧ (dif a b : K) < n * x ∧ s = dif a b * (n : L)⁻¹
  obtain ⟨a₀, b₀, h1, h2⟩ := floor hK x
  have bound : ∀ s, S s → s ≤ dif (a₀ + 1) b₀ := by
    rintro _ ⟨n, a, b, hn, h, rfl⟩
    rw [lt_iff_div hn] at h
    refine Classical.byContradiction fun hc => ?_
    have e : (dif (a₀ + 1) b₀ : L) = dif (a₀ + 1) b₀ * ((1 : Nat) : L)⁻¹ := by rw [cast_one]; grind
    have hc : (dif (a₀ + 1) b₀ : L) < dif a b * (n : L)⁻¹ := by grind
    rw [e, frac_lt (by decide) hn, ← frac_lt (L := K) (by decide) hn] at hc
    have e : (dif (a₀ + 1) b₀ : K) = dif (a₀ + 1) b₀ * ((1 : Nat) : K)⁻¹ := by rw [cast_one]; grind
    rw [← e] at hc
    unfold dif at *; rw [cast_succ] at hc; grind
  obtain ⟨y, hy1, hy2⟩ := hL S ⟨_, 1, a₀, b₀, by decide, by rw [cast_one]; grind, rfl⟩ ⟨_, bound⟩
  refine ⟨y, fun n a b => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e1 : ((0 : Nat) : K) * x = dif 0 0 := by unfold dif; rw [cast_zero]; grind
    have e2 : ((0 : Nat) : L) * y = dif 0 0 := by unfold dif; rw [cast_zero]; grind
    rw [e1, e2, dif_lt, dif_lt]
  constructor
  · intro h
    -- a larger fraction below `x`
    have hd : 0 < (n : K) * x - dif a b := by grind
    obtain ⟨m, hm⟩ := archimedes hK ((n * x - dif a b)⁻¹)
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · have := inv_pos hd; rw [cast_zero] at hm; grind
      · exact h0
    have hm' := OrderedRing.mul_lt_mul_of_pos_right hm hd
    have hs : S (dif (a * m + 1) (b * m) * ((n * m : Nat) : L)⁻¹) := by
      refine ⟨n * m, a * m + 1, b * m, Nat.mul_pos hn hm0, ?_, rfl⟩
      unfold dif at *
      rw [cast_succ, Semiring.natCast_mul, Semiring.natCast_mul, Semiring.natCast_mul]; grind
    have h1 := hy1 _ hs
    have h2 : (dif a b : L) * (n : L)⁻¹ < dif (a * m + 1) (b * m) * ((n * m : Nat) : L)⁻¹ := by
      rw [frac_lt hn (Nat.mul_pos hn hm0)]
      have e1 : a * (n * m) = a * m * n := by rw [Nat.mul_comm n m, Nat.mul_assoc]
      have e2 : b * (n * m) = b * m * n := by rw [Nat.mul_comm n m, Nat.mul_assoc]
      rw [e1, e2, Nat.add_mul]; omega
    rw [lt_iff_div hn]; grind
  · intro h
    rw [lt_iff_div hn] at h
    refine Classical.byContradiction fun hc => ?_
    have := hy2 (dif a b * (n : L)⁻¹) (by
      rintro _ ⟨m, c, d, hm, h', rfl⟩
      refine Classical.byContradiction fun hg => ?_
      have hg : (dif a b : L) * (n : L)⁻¹ < dif c d * (m : L)⁻¹ := by grind
      rw [frac_lt hn hm, ← frac_lt (L := K) hn hm] at hg
      rw [lt_iff_div hm] at h'
      rw [lt_iff_div hn] at hc
      grind)
    grind

/-- The isomorphism -/
noncomputable def iso (hK : Complete K) (hL : Complete L) (x : K) : L := Classical.choose (exists_same hK hL x)

variable (hK : Complete K) (hL : Complete L)

theorem iso_same (x : K) : Same x (iso hK hL x) := Classical.choose_spec (exists_same hK hL x)

theorem iso_iso (x : K) : iso hL hK (iso hK hL x) = x :=
  Same.unique hK (iso_same hL hK _) (iso_same hK hL x).symm

theorem iso_add (x y : K) : iso hK hL (x + y) = iso hK hL x + iso hK hL y :=
  Same.add hK hL (iso_same hK hL x) (iso_same hK hL y) (iso_same hK hL _)

theorem iso_one : iso hK hL 1 = 1 := Same.unique hL (iso_same hK hL 1) Same.one

theorem iso_le (x y : K) : iso hK hL x ≤ iso hK hL y ↔ x ≤ y :=
  ⟨Same.le hK (iso_same hK hL x) (iso_same hK hL y), Same.le hL (iso_same hK hL x).symm (iso_same hK hL y).symm⟩

theorem iso_zero : iso hK hL 0 = 0 := by
  have h := iso_add hK hL 0 0
  have e : (0 : K) + 0 = 0 := by grind
  rw [e] at h; grind

theorem iso_neg (x : K) : iso hK hL (-x) = -iso hK hL x := by
  have h := iso_add hK hL x (-x)
  have e : x + -x = 0 := by grind
  rw [e, iso_zero] at h; grind

theorem iso_lt (x y : K) : iso hK hL x < iso hK hL y ↔ x < y := by
  have := iso_le hK hL y x
  constructor <;> intro h <;> grind

theorem iso_cast (n : Nat) : iso hK hL (n : K) = n := by
  induction n with
  | zero => rw [cast_zero, cast_zero, iso_zero]
  | succ n ih => rw [cast_succ, cast_succ, iso_add, ih, iso_one]

/-- An additive, monotone function that maps 1 to 1 is the isomorphism. -/
theorem eq_iso (f : K → L) (hadd : ∀ x y, f (x + y) = f x + f y) (hone : f 1 = 1) (hlt : ∀ x y, x < y → f x < f y)
    (x : K) : f x = iso hK hL x := by
  have h0 : f 0 = 0 := by
    have h := hadd 0 0
    have e : (0 : K) + 0 = 0 := by grind
    rw [e] at h; grind
  have hn : ∀ (n : Nat) x, f (n * x) = n * f x := by
    intro n x
    induction n with
    | zero =>
      have e : ((0 : Nat) : K) * x = 0 := by rw [cast_zero]; grind
      rw [e, h0, cast_zero]; grind
    | succ n ih =>
      have e : ((n + 1 : Nat) : K) * x = n * x + x := by rw [cast_succ]; grind
      rw [e, hadd, ih, cast_succ]; grind
  have hc : ∀ n : Nat, f (n : K) = n := by
    intro n
    have h := hn n 1
    have e : (n : K) * 1 = n := by grind
    rw [e, hone] at h; grind
  have hneg : ∀ x, f (-x) = -f x := by
    intro x
    have h := hadd x (-x)
    have e : x + -x = 0 := by grind
    rw [e, h0] at h; grind
  have hd : ∀ a b : Nat, f (dif a b) = dif a b := by
    intro a b
    have e : (dif a b : K) = a + -(b : K) := by unfold dif; grind
    rw [e, hadd, hneg, hc, hc]; unfold dif; grind
  have hlt' : ∀ x y, f x < f y → x < y := by
    intro x y h
    refine Classical.byContradiction fun hc => ?_
    rcases Classical.em (x = y) with rfl | hne
    · grind
    · have := hlt y x (by grind); grind
  refine Same.unique hL (fun n a b => ?_) (iso_same hK hL x)
  rw [← hn, ← hd]
  exact ⟨hlt _ _, hlt' _ _⟩

theorem iso_mul (x c : K) : iso hK hL (x * c) = iso hK hL x * iso hK hL c := by
  have pos : ∀ c : K, 0 < c → iso hK hL (x * c) = iso hK hL x * iso hK hL c := by
    intro c hc
    have hc' : 0 < iso hK hL c := by have := (iso_lt hK hL 0 c).2 hc; rwa [iso_zero] at this
    have := eq_iso hK hL (fun x => iso hK hL (x * c) * (iso hK hL c)⁻¹)
      (fun x y => by
        have e : (x + y) * c = x * c + y * c := by grind
        show iso hK hL ((x + y) * c) * _ = _
        rw [e, iso_add]; grind)
      (by
        have e : 1 * c = c := by grind
        show iso hK hL (1 * c) * _ = _
        rw [e]; grind)
      (fun x y h => OrderedRing.mul_lt_mul_of_pos_right
        ((iso_lt hK hL _ _).2 (OrderedRing.mul_lt_mul_of_pos_right h hc)) (inv_pos hc')) x
    grind
  rcases Classical.em (0 < c) with h | h
  · exact pos c h
  rcases Classical.em (c = 0) with rfl | h0
  · have e : x * 0 = 0 := by grind
    rw [e, iso_zero]; grind
  · have := pos (-c) (by grind)
    have e : x * -c = -(x * c) := by grind
    rw [e, iso_neg, iso_neg] at this; grind

theorem iso_inv (x : K) : iso hK hL x⁻¹ = (iso hK hL x)⁻¹ := by
  rcases Classical.em (x = 0) with rfl | h
  · have e : (0 : K)⁻¹ = 0 := Field.inv_zero
    have e' : (0 : L)⁻¹ = 0 := Field.inv_zero
    rw [e, iso_zero, e']
  · have h1 := iso_mul hK hL x x⁻¹
    have e : x * x⁻¹ = 1 := by grind
    rw [e, iso_one] at h1
    have : iso hK hL x ≠ 0 := by
      intro h0; rw [h0] at h1; grind
    grind

end two
end HOL.Port.Unique
