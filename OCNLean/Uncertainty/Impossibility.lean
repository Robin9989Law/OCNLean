/-
# Impossibility of Strict Monoidality

The probabilistic projection `proj_Pi` cannot be a strict monoidal
homomorphism with respect to the paper consensus `paperConsensus` and the
probabilistic product.  The family `o^(n)` provides an explicit counterexample:
the projected consensus differs from the product of projections by a term
linear in the uncertainty `u`.
-/

import OCNLean.Uncertainty.Opinion
import OCNLean.Uncertainty.Projection
import OCNLean.Uncertainty.Tightness
import OCNLean.Quantale.Instances
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace OCNLean

/-- For the family `o^(n)` the projected consensus is not equal to the product
of the projections.  In fact the difference is asymptotically `2/n`, so strict
monoidality fails for every sufficiently large `n`. -/
theorem projPi_not_strict_monoidal :
    ∃ o : SubjectiveOpinion,
      (proj_Pi (paperConsensus o) : ℝ) ≠ (proj_Pi o : ℝ) * (proj_Pi o : ℝ) := by
  use oFamily 2 (by norm_num)
  have h1 : (proj_Pi (paperConsensus (oFamily 2 (by norm_num))) : ℝ) = 5 / 6 := by
    have hdenom : (oFamily 2 (by norm_num)).b ^ 2 + (oFamily 2 (by norm_num)).u ^ 2 / (2 : ℝ) ≠ 0 := by
      norm_num [oFamily]
    simp [paperConsensus, hdenom, proj_Pi, projected, oFamily]
    all_goals norm_num [oFamily]
  have h2 : (proj_Pi (oFamily 2 (by norm_num)) : ℝ) = 3 / 4 := by
    simp [proj_Pi, projected, oFamily]
    all_goals norm_num [oFamily]
  rw [h1, h2]
  norm_num

end OCNLean
