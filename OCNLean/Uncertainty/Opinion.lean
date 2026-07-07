/-
# Subjective Opinions

This file defines Josang-style binomial subjective opinions
`(b, d, u, a)` with `b + d + u = 1` and the projected probability
`b + a·u`.  It also defines the paper's consensus fusion for two identical
opinions with `d = 0`.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace OCNLean

/-- A binomial subjective opinion with belief `b`, disbelief `d`, uncertainty
`u` and base rate `a`.

This is Definition 2.1 of the paper. -/
structure SubjectiveOpinion where
  b : ℝ
  d : ℝ
  u : ℝ
  a : ℝ
  sum_eq : b + d + u = 1
  nonneg_b : 0 ≤ b
  nonneg_d : 0 ≤ d
  nonneg_u : 0 ≤ u
  rate_a : 0 ≤ a ∧ a ≤ 1

/-- Projected probability of an opinion.

This is the paper's concrete probabilistic projection `E(ω) = b + a·u`.  The
abstract `Projection` instance for the probabilistic quantale also uses this
formula; see `Uncertainty/Projection.lean`. -/
def projected (o : SubjectiveOpinion) : ℝ := o.b + o.a * o.u

lemma projected_mem_Icc (o : SubjectiveOpinion) : projected o ∈ Set.Icc 0 1 := by
  constructor
  · dsimp [projected]
    nlinarith [o.sum_eq, o.nonneg_b, o.nonneg_u, o.rate_a.1]
  · dsimp [projected]
    nlinarith [o.sum_eq, o.nonneg_d, o.nonneg_u, o.rate_a.2]

/-- The paper's consensus fusion for two *identical* opinions with `d = 0`.
For two such opinions `o = (b, 0, u, a)` the fused opinion is

  b_⊕ = b² / (b² + u² / 2)
  u_⊕ = (u² / 2) / (b² + u² / 2)
  d_⊕ = 0
  a_⊕ = a

When `b = u = 0` (the all-dogmatic case) the denominator vanishes; we return
`o` itself so that the operator is total. -/
noncomputable def paperConsensus (o : SubjectiveOpinion) : SubjectiveOpinion :=
  let denom : ℝ := o.b ^ 2 + o.u ^ 2 / (2 : ℝ)
  if h : denom = 0 then o
  else
    have hpos : denom > 0 := by
      have hne : denom ≠ 0 := h
      unfold denom at hne ⊢
      have hb : 0 ≤ o.b ^ 2 := sq_nonneg o.b
      have hu : 0 ≤ o.u ^ 2 / (2 : ℝ) := by
        apply div_nonneg
        · apply pow_two_nonneg
        · norm_num
      by_contra hle
      push_neg at hle
      have h0 : o.b ^ 2 = 0 := by nlinarith [hb, hu, hle]
      have h0' : o.u ^ 2 / (2 : ℝ) = 0 := by nlinarith [hb, hu, hle]
      have h00 : o.b ^ 2 + o.u ^ 2 / (2 : ℝ) = 0 := by linarith [h0, h0']
      contradiction
    { b := o.b ^ 2 / denom
      d := (0 : ℝ)
      u := (o.u ^ 2 / (2 : ℝ)) / denom
      a := o.a
      sum_eq := by
        have h1 : o.b ^ 2 / denom + (o.u ^ 2 / (2 : ℝ)) / denom = 1 := by
          field_simp [hpos]
          ring
        linarith [h1]
      nonneg_b := by
        apply div_nonneg
        · apply pow_two_nonneg
        · linarith [hpos]
      nonneg_d := by norm_num
      nonneg_u := by
        apply div_nonneg
        · apply div_nonneg
          · apply pow_two_nonneg
          · norm_num
        · linarith [hpos]
      rate_a := o.rate_a }

/-- If `o` has `d = 0`, `b + u = 1`, and at least one of `b`, `u` is positive,
then `paperConsensus o` is a valid opinion.  (The construction above already
produces a valid opinion; this lemma records the conditions under which the
all-dogmatic fallback is avoided.) -/
lemma paperConsensus_valid {o : SubjectiveOpinion}
    (_hd : o.d = 0) (_hsum : o.b + o.u = 1) (_hpos : o.b > 0 ∨ o.u > 0) :
    (paperConsensus o).b + (paperConsensus o).d + (paperConsensus o).u = 1 :=
  (paperConsensus o).sum_eq

end OCNLean
