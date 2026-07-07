/-
# Dempster--Shafer Conflict Bounds

This file defines the unnormalized Dempster--Shafer conflict for two binary
opinions and establishes the common lower bound with the product of positive
and negative belief under a complementary-evidence assumption.  It also
compares the algebraic conflict `projected pos * projected neg` with the
Dempster--Shafer conflict and exhibits configurations where either can be
larger.
-/

import OCNLean.Uncertainty.Opinion
import OCNLean.Uncertainty.Projection
import OCNLean.Quantale.Instances
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace OCNLean

/-- Unnormalized Dempster--Shafer conflict between a positive and a negative
binary opinion.

For binary opinions corresponding to masses `m⁺({p})=b⁺`, `m⁺({¬p})=d⁺`,
`m⁺(Θ)=u⁺` and similarly for `m⁻`, the only disjoint focal-set pairs are
`({p},{¬p})` and `({¬p},{p})`, giving `b⁺d⁻ + d⁺b⁻`. -/
def dsConflict (pos neg : SubjectiveOpinion) : ℝ :=
  pos.b * neg.d + pos.d * neg.b

section Bounds

variable (pos neg : SubjectiveOpinion)

/-- With unbiased base rate `a = 1/2`, the algebraic conflict (product of the
two projected probabilities) is at least the product of the two beliefs. -/
theorem algConflict_ge_belief_product
    (ha : pos.a = 1 / 2 ∧ neg.a = 1 / 2) :
    projected pos * projected neg ≥ pos.b * neg.b := by
  have h1 : projected pos ≥ pos.b := by
    simp [projected, ha]
    nlinarith [pos.sum_eq, pos.nonneg_u, pos.rate_a.1]
  have h2 : projected neg ≥ neg.b := by
    simp [projected, ha]
    nlinarith [neg.sum_eq, neg.nonneg_u, neg.rate_a.1]
  have h3 : 0 ≤ projected pos := (projected_mem_Icc pos).1
  have h4 : 0 ≤ projected neg := (projected_mem_Icc neg).1
  apply mul_le_mul
  · exact h1
  · exact h2
  · exact neg.nonneg_b
  · exact h3

/-- The unnormalized DS conflict is at least the product of the two beliefs,
provided the two opinions are complementary: each disbelief is at least the
other belief.  This is the lower-bound half of Lemma 6.4. -/
theorem dsConflict_ge_belief_product
    (hcomp : pos.d ≥ neg.b ∧ neg.d ≥ pos.b) :
    dsConflict pos neg ≥ pos.b * neg.b := by
  simp [dsConflict]
  have h1 : pos.b * neg.d ≥ pos.b * pos.b := by
    apply mul_le_mul_of_nonneg_left
    · linarith [hcomp.2]
    · exact pos.nonneg_b
  have h2 : pos.d * neg.b ≥ neg.b * neg.b := by
    apply mul_le_mul_of_nonneg_right
    · linarith [hcomp.1]
    · exact neg.nonneg_b
  have h3 : pos.b * pos.b + neg.b * neg.b ≥ pos.b * neg.b := by
    nlinarith [sq_nonneg (pos.b - neg.b)]
  linarith [h1, h2, h3]

end Bounds

section Configurations

/-! ### Neither measure universally bounds the other

The algebraic conflict `projected pos * projected neg` and the unnormalized
Dempster--Shafer conflict `dsConflict pos neg` are not comparable in general.
We exhibit two complementary configurations: one where the algebraic conflict
is larger, and one where the DS conflict is larger. -/

/-- Algebraic conflict exceeds DS conflict when both beliefs are small but the
uncertainty is large. -/
lemma algConflict_gt_dsConflict :
    ∃ pos neg : SubjectiveOpinion,
      pos.a = 1 / 2 ∧ neg.a = 1 / 2 ∧
      pos.d ≥ neg.b ∧ neg.d ≥ pos.b ∧
      projected pos * projected neg > dsConflict pos neg := by
  use ⟨0.1, 0.1, 0.8, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨0.1, 0.1, 0.8, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  norm_num [projected, dsConflict]

/-- DS conflict exceeds algebraic conflict when both beliefs and disbeliefs are
large (so the uncertainty is zero). -/
lemma algConflict_lt_dsConflict :
    ∃ pos neg : SubjectiveOpinion,
      pos.a = 1 / 2 ∧ neg.a = 1 / 2 ∧
      pos.d ≥ neg.b ∧ neg.d ≥ pos.b ∧
      projected pos * projected neg < dsConflict pos neg := by
  use ⟨0.5, 0.5, 0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨0.5, 0.5, 0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  norm_num [projected, dsConflict]

end Configurations

section ZeroUncertainty

variable (pos neg : SubjectiveOpinion)

/-! ### Zero-uncertainty coincidence

When both opinions are dogmatic (`u = 0`), the DS conflict reduces to
`b_pos * d_neg + d_pos * b_neg`.  With complementary evidence (`d_pos = b_neg`
and `d_neg = b_pos`) this equals `b_pos + b_neg - 2*b_pos*b_neg`. -/

theorem dsConflict_zero_uncertainty
    (_hu_pos : pos.u = 0) (_hu_neg : neg.u = 0) :
    dsConflict pos neg = pos.b * neg.d + pos.d * neg.b := by
  simp [dsConflict]

theorem dsConflict_zero_uncertainty_coincidence
    (hu_pos : pos.u = 0) (hu_neg : neg.u = 0)
    (hcomp : pos.d = neg.b ∧ neg.d = pos.b) :
    dsConflict pos neg = pos.b + neg.b - 2 * pos.b * neg.b := by
  rw [dsConflict_zero_uncertainty pos neg hu_pos hu_neg]
  rw [hcomp.1, hcomp.2]
  nlinarith [pos.sum_eq, neg.sum_eq, hu_pos, hu_neg]

end ZeroUncertainty

end OCNLean
