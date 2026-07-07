/-
# Quantale Instances for OCN Trust Values

This file provides the three `Quantale` instances used in the OCN paper:

1. **Boolean** trust: `Bool` with product `∧` and join `∨`.
2. **Gödel / fuzzy** trust: the unit interval `[0,1]` with product `min`.
3. **Probabilistic product** trust: the unit interval `[0,1]` with product
   ordinary real multiplication.

The Boolean instance is global because `Bool` carries a unique quantale
structure of interest here.  The fuzzy and probabilistic instances are made
`local` because `[0,1]` has two different quantale structures; the user must
select one explicitly with `attribute [local instance] FuzzyQuantale` or
`ProbabilisticQuantale`.

The interval proofs are adapted from the OTEC reference formalization.
-/

import OCNLean.Quantale.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Pointwise
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Hom.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring

namespace OCNLean

/-- The closed unit interval `[0,1]` as a subtype of `ℝ`. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- The fact `0 ≤ 1` is needed for the `CompleteLattice (Icc 0 1)` instance. -/
instance : Fact ((0 : ℝ) ≤ 1) := ⟨by norm_num⟩

/-- Coercing a sup of unit-interval values equals the sup of the coercions. -/
lemma coe_iSup_unitInterval {ι : Type*} (f : ι → UnitInterval) :
    ↑(⨆ i, f i) = ⨆ i, (f i : ℝ) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [h]
  | inr _ => exact Set.Icc.coe_iSup (by norm_num : (0 : ℝ) ≤ 1)

lemma coe_inf_unitInterval (x y : UnitInterval) : ↑(x ⊓ y) = (↑x : ℝ) ⊓ (↑y : ℝ) := rfl

section NonInflationary

/-! ### Non-inflationarity

A quantale is *non-inflationary* if multiplying any value `a` by a value
bounded by `⊤` does not exceed the other factor.  Since `𝟙 = ⊤` in our three
quantales, this is `∀ a b, a ≤ ⊤ → a ⊗ b ≤ b`.  This property is used in the
fixed-point convergence argument for propagation. -/

class IsNonInflationary (V : Type*) [Quantale V] : Prop where
  nonInflationary : ∀ a b : V, a ≤ ⊤ → a ⊗ b ≤ b

export IsNonInflationary (nonInflationary)

end NonInflationary

section BooleanQuantale

/-! ### Boolean quantale: product is Boolean conjunction, join is `∨` -/

lemma bool_mul_assoc (a b c : Bool) :
    Bool.and (Bool.and a b) c = Bool.and a (Bool.and b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma bool_one_mul (a : Bool) : Bool.and true a = a := rfl
lemma bool_mul_one (a : Bool) : Bool.and a true = a := by cases a <;> rfl
lemma bool_mul_comm (a b : Bool) : Bool.and a b = Bool.and b a := by
  cases a <;> cases b <;> rfl

lemma bool_left_distrib {a : Bool} {ι : Type} {b : ι → Bool} :
    Bool.and a (⨆ i, b i) = ⨆ i, Bool.and a (b i) := by
  cases a
  · -- `false && x = false` on both sides
    cases isEmpty_or_nonempty ι with
    | inl h => simp [h]
    | inr _ => simp [iSup_const]
  · -- `true && x = x` on both sides
    simp [HMul.hMul]

lemma bool_right_distrib {ι : Type} {a : ι → Bool} {b : Bool} :
    Bool.and (⨆ i, a i) b = ⨆ i, Bool.and (a i) b := by
  cases b
  · cases isEmpty_or_nonempty ι with
    | inl h => simp [h]
    | inr _ => simp [iSup_const]
  · simp [HMul.hMul, Bool.and_comm]

/-- The Boolean quantale on `Bool`.  Multiplication is conjunction, the unit
(and top) is `true`, and the bottom is `false`. -/
noncomputable def BoolQuantale : Quantale Bool where
  __ := inferInstanceAs (CompleteLattice Bool)
  mul x y := Bool.and x y
  one := true
  mul_assoc := bool_mul_assoc
  one_mul := bool_one_mul
  mul_one := bool_mul_one
  left_distrib := bool_left_distrib
  right_distrib := bool_right_distrib
  one_eq_top := rfl
  mul_comm := bool_mul_comm
  imp a b := Bool.or (Bool.not a) b
  mul_le_imp_iff {a b c} := by
    cases a <;> cases b <;> cases c
    all_goals
      simp [HMul.hMul, LE.le, bot_le, top_le_iff]
      try tauto

/-- Make the Boolean quantale available by default. -/
noncomputable instance : Quantale Bool := BoolQuantale

/-- The Boolean quantale is non-inflationary: `a && b ≤ b`. -/
instance boolIsNonInflationary : IsNonInflationary Bool where
  nonInflationary a b ha := by
    cases a <;> cases b <;>
      simp [HMul.hMul, Mul.mul, BoolQuantale] <;> exact bot_le

end BooleanQuantale

section FuzzyQuantale

/-! ### Gödel / fuzzy quantale: product is `min` -/

/-- The fuzzy monoid structure on `[0,1]`. -/
def fuzzyMonoid : Monoid UnitInterval where
  mul x y := ⟨min (x : ℝ) (y : ℝ), by
    constructor
    · exact le_min x.2.1 y.2.1
    · exact min_le_iff.mpr (Or.inl x.2.2)⟩
  one := ⟨1, by norm_num⟩
  mul_one x := by
    ext
    simp [HMul.hMul, Mul.mul]
    exact x.2.2
  one_mul x := by
    ext
    simp [HMul.hMul, Mul.mul]
    exact x.2.2
  mul_assoc x y z := by
    ext
    simp [HMul.hMul, Mul.mul]
    rw [min_assoc]

/-- `min` distributes over arbitrary suprema inside `[0,1]`. -/
lemma min_iSup_unitInterval {ι : Type*} (a : UnitInterval) (f : ι → UnitInterval) :
    (a : ℝ) ⊓ (⨆ i, (f i : ℝ)) = ⨆ i, (a : ℝ) ⊓ (f i : ℝ) := by
  have key : a ⊓ (⨆ i, f i) = ⨆ i, a ⊓ f i := by
    cases isEmpty_or_nonempty ι with
    | inl h =>
        have h1 : ∀ i : ι, False := λ i => h.false i
        simp [h1]
    | inr _ =>
        apply le_antisymm
        · -- LHS ≤ RHS
          by_cases ha : a ≤ ⨆ i, f i
          · by_cases ha' : a < ⨆ i, f i
            · -- If `a < ⨆ f`, some `f i` exceeds `a`, so `a ⊓ f i = a`.
              have hex : ∃ i, a < f i := lt_iSup_iff.mp ha'
              rcases hex with ⟨i, hi⟩
              have h_lhs : a ⊓ (⨆ i, f i) ≤ a := inf_le_left
              have h_rhs : a ≤ ⨆ i, a ⊓ f i := by
                apply le_iSup_of_le i
                rw [min_eq_left (le_of_lt hi)]
              exact le_trans h_lhs h_rhs
            · -- `a = ⨆ f`
              have hle : ⨆ i, f i ≤ a := by simpa using ha'
              have heq : a = ⨆ i, f i := le_antisymm ha hle
              have h1 : a ⊓ (⨆ i, f i) = ⨆ i, f i := by
                rw [min_eq_left ha, heq]
              have h2 : ⨆ i, a ⊓ f i = ⨆ i, f i := by
                apply iSup_congr
                intro i
                rw [min_eq_right (show f i ≤ a by rw [heq]; exact le_iSup _ i)]
              rw [h1, h2]
          · -- `a > ⨆ f`
            have ha' : ⨆ i, f i < a := lt_of_not_ge ha
            have h1 : a ⊓ (⨆ i, f i) = ⨆ i, f i := min_eq_right (le_of_lt ha')
            have h2 : ⨆ i, a ⊓ f i = ⨆ i, f i := by
              apply iSup_congr
              intro i
              rw [min_eq_right (show f i ≤ a by
                have hfi : f i ≤ ⨆ j, f j := le_iSup _ i
                have hsup : ⨆ j, f j ≤ a := le_of_lt ha'
                exact le_trans hfi hsup)]
            rw [h1, h2]
        · -- RHS ≤ LHS
          apply iSup_le
          intro i
          exact inf_le_inf_left a (le_iSup _ i)
  have h := congr_arg Subtype.val key
  simpa [coe_iSup_unitInterval, coe_inf_unitInterval] using h

/-- Symmetric form of `min_iSup_unitInterval`. -/
lemma iSup_min_unitInterval {ι : Type*} (f : ι → UnitInterval) (a : UnitInterval) :
    (⨆ i, (f i : ℝ)) ⊓ (a : ℝ) = ⨆ i, (f i : ℝ) ⊓ (a : ℝ) := by
  rw [min_comm (⨆ i, (f i : ℝ)) (a : ℝ)]
  rw [min_iSup_unitInterval a f]
  congr; funext i; rw [min_comm]

/-- Gödel implication for the fuzzy quantale. -/
noncomputable def fuzzyImp (x y : UnitInterval) : UnitInterval :=
  if x ≤ y then ⟨(1 : ℝ), by norm_num⟩ else y

/-- The fuzzy / Gödel quantale on `[0,1]`. -/
noncomputable def FuzzyQuantale : Quantale UnitInterval where
  __ := inferInstanceAs (CompleteLattice UnitInterval)
  __ := fuzzyMonoid
  mul_comm x y := by
    ext
    have h1 : (x * y : UnitInterval).1 = min (x : ℝ) (y : ℝ) := by
      simp [HMul.hMul, Mul.mul, fuzzyMonoid]
    have h2 : (y * x : UnitInterval).1 = min (y : ℝ) (x : ℝ) := by
      simp [HMul.hMul, Mul.mul, fuzzyMonoid]
    rw [h1, h2]
    exact min_comm (x : ℝ) (y : ℝ)
  imp := fuzzyImp
  mul_le_imp_iff {a b c} := by
    have h2 : b ≤ fuzzyImp a c ↔ (a ≤ c) ∨ (b ≤ c) := by
      simp [fuzzyImp]
      split_ifs with hac
      · constructor
        · intro; left; exact hac
        · intro; exact b.2.2
      · constructor
        · intro h; right; exact h
        · intro h
          rcases h with (hac' | hbc)
          · exact absurd hac' hac
          · exact hbc
    rw [h2]
    constructor
    · intro h
      have h : min (a : ℝ) (b : ℝ) ≤ (c : ℝ) := h
      by_cases hab : (a : ℝ) ≤ (b : ℝ)
      · left
        have hmin : min (a : ℝ) (b : ℝ) = (a : ℝ) := min_eq_left hab
        have : (a : ℝ) ≤ (c : ℝ) := by linarith
        exact this
      · right
        have hmin : min (a : ℝ) (b : ℝ) = (b : ℝ) := min_eq_right (le_of_not_ge hab)
        have : (b : ℝ) ≤ (c : ℝ) := by linarith
        exact this
    · intro h
      rcases h with (hac | hbc)
      · have hac' : (a : ℝ) ≤ (c : ℝ) := hac
        have : min (a : ℝ) (b : ℝ) ≤ (a : ℝ) := min_le_left _ _
        have : min (a : ℝ) (b : ℝ) ≤ (c : ℝ) := by linarith
        exact this
      · have hbc' : (b : ℝ) ≤ (c : ℝ) := hbc
        have : min (a : ℝ) (b : ℝ) ≤ (b : ℝ) := min_le_right _ _
        have : min (a : ℝ) (b : ℝ) ≤ (c : ℝ) := by linarith
        exact this
  left_distrib {a ι b} := by
    ext
    simp [HMul.hMul, Mul.mul, fuzzyMonoid, coe_iSup_unitInterval, min_iSup_unitInterval]
  right_distrib {ι a b} := by
    ext
    simp [HMul.hMul, Mul.mul, fuzzyMonoid, coe_iSup_unitInterval, iSup_min_unitInterval]
  one_eq_top := by
    apply le_antisymm
    · exact le_top
    · rw [← sSup_univ]
      apply sSup_le
      intro x _
      exact x.2.2

/-- The fuzzy quantale is non-inflationary: `min a b ≤ b`. -/
noncomputable local instance : Quantale UnitInterval := FuzzyQuantale
instance fuzzyIsNonInflationary : IsNonInflationary UnitInterval where
  nonInflationary a b ha := by
    simp [HMul.hMul, FuzzyQuantale]
    apply min_le_right

end FuzzyQuantale

section ProbabilisticQuantale

/-! ### Probabilistic product quantale: product is real multiplication -/

/-- The probabilistic monoid structure on `[0,1]`. -/
def probabilisticMonoid : Monoid UnitInterval where
  mul x y := ⟨(x : ℝ) * (y : ℝ), by
    constructor
    · apply mul_nonneg x.2.1 y.2.1
    · nlinarith [x.2.1, x.2.2, y.2.1, y.2.2]⟩
  one := ⟨1, by norm_num⟩
  mul_one x := by
    apply Subtype.ext
    show (x : ℝ) * (1 : ℝ) = (x : ℝ)
    rw [mul_one]
  one_mul x := by
    apply Subtype.ext
    show (1 : ℝ) * (x : ℝ) = (x : ℝ)
    rw [one_mul]
  mul_assoc x y z := by
    apply Subtype.ext
    show ((x : ℝ) * (y : ℝ)) * (z : ℝ) = (x : ℝ) * ((y : ℝ) * (z : ℝ))
    rw [mul_assoc]

/-- Coercion of the probabilistic product is the real product. -/
lemma coe_mul_unitInterval (x y : UnitInterval) :
    ↑(probabilisticMonoid.mul x y) = (↑x : ℝ) * (↑y : ℝ) := rfl

/-- Residuation for the probabilistic quantale: `a ⊸ c = min 1 (c / a)`
(with convention `0 ⊸ c = 1`). -/
noncomputable def probabilisticImp (x y : UnitInterval) : UnitInterval :=
  if hx : x.1 = 0 then ⟨(1 : ℝ), by norm_num⟩ else
    ⟨min 1 (y.1 / x.1), by
      constructor
      · apply le_min
        · norm_num
        · apply div_nonneg y.2.1
          have hx' : x.1 > 0 := by
            apply lt_of_le_of_ne x.2.1
            symm
            exact hx
          exact le_of_lt hx'
      · apply min_le_iff.mpr
        left
        norm_num⟩

/-- Residuation inequality for the probabilistic quantale. -/
lemma probabilisticImp_le_iff (a b c : UnitInterval) :
    b ≤ probabilisticImp a c ↔ probabilisticMonoid.mul a b ≤ c := by
  have h1 : probabilisticMonoid.mul a b ≤ c ↔ (a : ℝ) * (b : ℝ) ≤ (c : ℝ) := by
    rw [show probabilisticMonoid.mul a b ≤ c ↔ ↑(probabilisticMonoid.mul a b) ≤ (c : ℝ) by rfl]
    rw [coe_mul_unitInterval]
  have h2 : b ≤ probabilisticImp a c ↔ (b : ℝ) ≤ (probabilisticImp a c : ℝ) := Iff.rfl
  rw [h1, h2]
  unfold probabilisticImp
  split_ifs with ha0
  simp only [Subtype.coe_mk]
  · -- a = 0
    simp [ha0]
    constructor
    · intro; linarith [c.2.1]
    · intro; exact b.2.2
  · -- a ≠ 0
    constructor
    · -- forward
      intro h
      have ha : (a : ℝ) > 0 := lt_of_le_of_ne a.2.1 (Ne.symm ha0)
      have h1 : (b : ℝ) ≤ (c : ℝ) / (a : ℝ) := by
        have hmin : (b : ℝ) ≤ min 1 ((c : ℝ) / (a : ℝ)) := h
        have hdiv : min 1 ((c : ℝ) / (a : ℝ)) ≤ (c : ℝ) / (a : ℝ) := min_le_right _ _
        linarith
      have h2 : (b : ℝ) * (a : ℝ) ≤ (c : ℝ) := (le_div_iff₀ ha).mp h1
      linarith [h2, _root_.mul_comm (a : ℝ) (b : ℝ)]
    · -- backward
      intro h
      have ha : (a : ℝ) > 0 := lt_of_le_of_ne a.2.1 (Ne.symm ha0)
      have h2 : (b : ℝ) * (a : ℝ) ≤ (c : ℝ) := by linarith [h, _root_.mul_comm (a : ℝ) (b : ℝ)]
      have h1 : (b : ℝ) ≤ (c : ℝ) / (a : ℝ) := (le_div_iff₀ ha).mpr h2
      exact le_min b.2.2 h1

/-- The probabilistic product quantale on `[0,1]`. -/
noncomputable def ProbabilisticQuantale : Quantale UnitInterval where
  __ := inferInstanceAs (CompleteLattice UnitInterval)
  __ := probabilisticMonoid
  mul_comm x y := by
    ext
    have h1 : (x * y : UnitInterval).1 = (x : ℝ) * (y : ℝ) := by
      simp [HMul.hMul, Mul.mul, probabilisticMonoid]
    have h2 : (y * x : UnitInterval).1 = (y : ℝ) * (x : ℝ) := by
      simp [HMul.hMul, Mul.mul, probabilisticMonoid]
    rw [h1, h2]
    exact _root_.mul_comm (x : ℝ) (y : ℝ)
  imp := probabilisticImp
  mul_le_imp_iff {a b c} := by
    exact (probabilisticImp_le_iff a b c).symm
  left_distrib {a ι b} := by
    ext
    simp [HMul.hMul, Mul.mul, probabilisticMonoid, coe_iSup_unitInterval]
    exact Real.mul_iSup_of_nonneg a.2.1 (λ i => (b i : ℝ))
  right_distrib {ι a b} := by
    ext
    simp [HMul.hMul, Mul.mul, probabilisticMonoid, coe_iSup_unitInterval]
    exact Real.iSup_mul_of_nonneg b.2.1 (λ i => (a i : ℝ))
  one_eq_top := by
    apply le_antisymm
    · exact le_top
    · rw [← sSup_univ]
      apply sSup_le
      intro x _
      exact x.2.2

/-- The probabilistic quantale is non-inflationary: `a * b ≤ b` when `a ≤ 1`. -/
noncomputable local instance : Quantale UnitInterval := ProbabilisticQuantale
instance probabilisticIsNonInflationary : IsNonInflationary UnitInterval where
  nonInflationary a b ha := by
    have h : (a ⊗ b : UnitInterval) = probabilisticMonoid.mul a b := rfl
    change (a ⊗ b : ℝ) ≤ (b : ℝ)
    rw [h, coe_mul_unitInterval]
    nlinarith [a.2.1, a.2.2, b.2.1, b.2.2]

end ProbabilisticQuantale

end OCNLean
