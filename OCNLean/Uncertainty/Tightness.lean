/-
# Tightness of the Composition Error Bound

For the concrete probabilistic projection `proj_Pi(ω) = b + a·u` and the family
`o^(n) = (1-1/n, 0, 1/n, 1/n)` we show that the direct difference

  proj_Pi(paperConsensus o^(n)) - proj_Pi(o^(n))²

is asymptotic to `2·u^(n) - (u^(n))²`, i.e. the ratio tends to `1`.  This means
that the linear-in-`u` error is unavoidable: no tighter bound depending only on
`u` can hold for the concrete probabilistic projection.

(The abstract `compError` of Definition 5.2 collapses to `⊤` for this example,
because the probabilistic product is residuated and the projected consensus is
larger than the product of the projections.  The meaningful tightness statement
is therefore phrased in terms of the direct difference, which is the quantity
that any useful residual bound must control.)
-/

import OCNLean.Uncertainty.Opinion
import OCNLean.Uncertainty.Projection
import OCNLean.Quantale.Instances
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace OCNLean

/-- The family `o^(n) = (1-1/n, 0, 1/n, 1/n)` used to expose the linear
uncertainty term in the probabilistic projection. -/
noncomputable def oFamily (n : ℕ) (hn : n > 0) : SubjectiveOpinion :=
  let ε : ℝ := 1 / n
  { b := 1 - ε
    d := 0
    u := ε
    a := ε
    sum_eq := by field_simp
    nonneg_b := by
      have hn' : (n : ℝ) ≥ 1 := by exact_mod_cast show n ≥ 1 by linarith
      have h : 1 / (n : ℝ) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
      linarith
    nonneg_d := by norm_num
    nonneg_u := by positivity
    rate_a := ⟨by positivity, by
      have hn' : (n : ℝ) ≥ 1 := by exact_mod_cast show n ≥ 1 by linarith
      have h : 1 / (n : ℝ) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
      linarith⟩ }

lemma oFamily_proj_formula (n : ℕ) (hn : n > 0) :
    (proj_Pi (oFamily n hn) : ℝ) = 1 - 1 / n + (1 / n : ℝ) ^ 2 := by
  simp [proj_Pi, projected, oFamily]
  ring

lemma oFamily_consensus_proj_formula (n : ℕ) (hn : n > 0) :
    (proj_Pi (paperConsensus (oFamily n hn)) : ℝ) =
      ((1 - 1 / n : ℝ) ^ 2 + (1 / n : ℝ) ^ 3 / 2) /
      ((1 - 1 / n : ℝ) ^ 2 + (1 / n : ℝ) ^ 2 / 2) := by
  have hdenom : (oFamily n hn).b ^ 2 + (oFamily n hn).u ^ 2 / (2 : ℝ) ≠ 0 := by
    simp [oFamily]
    positivity
  have hpb : (paperConsensus (oFamily n hn)).b =
      (oFamily n hn).b ^ 2 / ((oFamily n hn).b ^ 2 + (oFamily n hn).u ^ 2 / (2 : ℝ)) := by
    simp [paperConsensus, hdenom]
  have hpu : (paperConsensus (oFamily n hn)).u =
      ((oFamily n hn).u ^ 2 / (2 : ℝ)) / ((oFamily n hn).b ^ 2 + (oFamily n hn).u ^ 2 / (2 : ℝ)) := by
    simp [paperConsensus, hdenom]
  have hpa : (paperConsensus (oFamily n hn)).a = (oFamily n hn).a := by
    simp [paperConsensus, hdenom]
  simp only [proj_Pi, projected, hpb, hpu, hpa]
  simp only [oFamily]
  field_simp
  ring

/-- The tightness ratio for index `n`.  The value at `n = 0` is irrelevant for
the limit and is set to `0`. -/
noncomputable def tightnessRatio (n : ℕ) : ℝ :=
  if hn : n > 0 then
    (proj_Pi (paperConsensus (oFamily n hn)) - proj_Pi (oFamily n hn) * proj_Pi (oFamily n hn)) /
    (2 * (oFamily n hn).u - (oFamily n hn).u ^ 2)
  else 0

/-- Rational function of `ε = 1/n` to which the tightness ratio simplifies. -/
noncomputable def tightnessG (ε : ℝ) : ℝ :=
  (2 - (15 / 2) * ε + (23 / 2) * ε ^ 2 - (19 / 2) * ε ^ 3 + 5 * ε ^ 4 - (3 / 2) * ε ^ 5) /
  ((1 - 2 * ε + (3 / 2) * ε ^ 2) * (2 - ε))

/-- Equivalent polynomial ratio in the family index `n`. -/
noncomputable def polyRatio (n : ℕ) : ℝ :=
  (4 * (n : ℝ) ^ 5 - 15 * (n : ℝ) ^ 4 + 23 * (n : ℝ) ^ 3 - 19 * (n : ℝ) ^ 2 + 10 * (n : ℝ) - 3) /
  (4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2)

/-- The tightness ratio equals the polynomial ratio `polyRatio n`. -/
lemma tightnessRatio_eq_poly (n : ℕ) (hn : n > 0) :
    tightnessRatio n = polyRatio n := by
  have h1 := oFamily_proj_formula n hn
  have h2 := oFamily_consensus_proj_formula n hn
  have hu : (oFamily n hn).u = 1 / (n : ℝ) := by simp [oFamily]
  have hn' : (n : ℝ) > 0 := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hpos1 : 2 * (1 / (n : ℝ)) - (1 / (n : ℝ)) ^ 2 > 0 := by
    have hn1 : (n : ℝ) ≥ 1 := by exact_mod_cast show n ≥ 1 by linarith
    have h : 2 * (1 / (n : ℝ)) - (1 / (n : ℝ)) ^ 2 = (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2 := by
      field_simp
      ring
    rw [h]
    apply div_pos
    · nlinarith
    · positivity
  have hpos2 : (1 - 1 / (n : ℝ)) ^ 2 + (1 / (n : ℝ)) ^ 2 / (2 : ℝ) > 0 := by
    have hn1 : (n : ℝ) ≥ 1 := by exact_mod_cast show n ≥ 1 by linarith
    have h1 : 1 - 1 / (n : ℝ) ≥ 0 := by
      have h : 1 / (n : ℝ) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
      linarith
    have h2 : (1 / (n : ℝ)) ^ 2 / (2 : ℝ) > 0 := by positivity
    nlinarith [sq_nonneg (1 - 1 / (n : ℝ))]
  have hpos4 : 4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 > 0 := by
    have hn1 : (n : ℝ) ≥ 1 := by exact_mod_cast show n ≥ 1 by linarith
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 - n), sq_nonneg ((n : ℝ) - 1)]
  unfold tightnessRatio polyRatio
  simp only [hn, h1, h2, hu]
  have hden1 : (1 - 1 / (n : ℝ)) ^ 2 + (1 / (n : ℝ)) ^ 2 / (2 : ℝ) ≠ 0 := by positivity
  have hden2 : 2 * (1 / (n : ℝ)) - (1 / (n : ℝ)) ^ 2 ≠ 0 := by linarith [hpos1]
  have hden3 : 4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 ≠ 0 := by linarith [hpos4]
  apply (div_eq_div_iff hden2 hden3).mpr
  field_simp [hden1, hn_ne]
  ring

/-- The composition-error bound `u + u - u²` is tight for the probabilistic
projection: the ratio of the actual difference to the bound tends to `1`. -/
theorem projPi_tightness :
    Filter.Tendsto tightnessRatio Filter.atTop (nhds 1) := by
  have h_eventually : ∀ᶠ n in Filter.atTop, tightnessRatio n = polyRatio n := by
    apply Filter.eventually_atTop.mpr
    use 1
    intro n hn
    exact tightnessRatio_eq_poly n (by linarith)
  apply Filter.Tendsto.congr' (Filter.EventuallyEq.symm h_eventually)
  have h_diff : ∀ n ≥ 1, polyRatio n - 1 =
      (-5 * (n : ℝ) ^ 4 + 13 * (n : ℝ) ^ 3 - 16 * (n : ℝ) ^ 2 + 10 * (n : ℝ) - 3) /
      (4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2) := by
    intro n hn
    have hn' : (n : ℝ) > 0 := by exact_mod_cast (show n > 0 by omega)
    have hn1 : (n : ℝ) ≥ 1 := by exact_mod_cast (show n ≥ 1 by omega)
    have hden : 4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 ≠ 0 := by
      have hfact : 4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 =
          (n : ℝ) ^ 2 * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 3) := by ring
      have h1 : (n : ℝ) ^ 2 > 0 := by positivity
      have h2 : 2 * (n : ℝ) - 1 > 0 := by nlinarith
      have h3 : 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 3 > 0 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
      rw [hfact]
      positivity
    unfold polyRatio
    field_simp [hden]
    ring
  have h_tendsto0 : Filter.Tendsto (λ n : ℕ => polyRatio n - 1) Filter.atTop (nhds 0) := by
    let aux (n : ℕ) : ℝ := if n = 0 then 0 else polyRatio n - 1
    let bound (n : ℕ) : ℝ := if n = 0 then 1 else 70 / (n : ℝ)
    have heq : ∀ᶠ n in Filter.atTop, aux n = (λ n => polyRatio n - 1) n := by
      apply Filter.eventually_atTop.mpr
      use 1
      intro n hn
      by_cases hn0 : n = 0
      · omega
      · simp [aux, hn0]
    apply Filter.Tendsto.congr' heq
    have h_bound : ∀ n : ℕ, |aux n| ≤ bound n := by
      intro n
      by_cases hn0 : n = 0
      · -- isolated value, irrelevant for the limit
        simp [aux, bound, hn0]
      · -- `n ≥ 1`
        have hn1 : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr hn0
        simp [aux, bound, hn0]
        rw [h_diff n hn1]
        by_cases hn4 : n ≤ 3
        · -- check the finitely many small values explicitly
          interval_cases n <;> norm_num [abs]
        · -- `n ≥ 4`: polynomial bound
          have hn4' : (n : ℝ) ≥ 4 := by exact_mod_cast (show n ≥ 4 by omega)
          have h1 : |(-5 * (n : ℝ) ^ 4 + 13 * (n : ℝ) ^ 3 - 16 * (n : ℝ) ^ 2 + 10 * (n : ℝ) - 3)| ≤ 70 * (n : ℝ) ^ 4 := by
            have h2 : -70 * (n : ℝ) ^ 4 ≤ -5 * (n : ℝ) ^ 4 + 13 * (n : ℝ) ^ 3 - 16 * (n : ℝ) ^ 2 + 10 * (n : ℝ) - 3 := by
              nlinarith [sq_nonneg ((n : ℝ) ^ 2 - n), sq_nonneg ((n : ℝ) - 1), sq_nonneg ((n : ℝ) ^ 2 - 1)]
            have h3 : -5 * (n : ℝ) ^ 4 + 13 * (n : ℝ) ^ 3 - 16 * (n : ℝ) ^ 2 + 10 * (n : ℝ) - 3 ≤ 70 * (n : ℝ) ^ 4 := by
              nlinarith [sq_nonneg ((n : ℝ) ^ 2 - n), sq_nonneg ((n : ℝ) - 1), sq_nonneg ((n : ℝ) ^ 2 - 1)]
            apply abs_le.mpr
            constructor <;> linarith
          have h2 : |4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2| ≥ (n : ℝ) ^ 5 := by
            have h3 : 4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 ≥ (n : ℝ) ^ 5 := by
              nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 2 * n), sq_nonneg ((n : ℝ) - 2)]
            have h4 : 0 ≤ (n : ℝ) ^ 5 := by positivity
            rw [abs_of_nonneg (by nlinarith)]
            linarith
          have h3 : |(-5 * (n : ℝ) ^ 4 + 13 * (n : ℝ) ^ 3 - 16 * (n : ℝ) ^ 2 + 10 * (n : ℝ) - 3) /
                     (4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2)| ≤
                    70 * (n : ℝ) ^ 4 / (n : ℝ) ^ 5 := by
            rw [abs_div]
            have hden_pos : |4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2| > 0 := by
              have h5 : (n : ℝ) ^ 5 > 0 := by positivity
              have h6 : |4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2| ≥ (n : ℝ) ^ 5 := by
                linarith [h2]
              linarith [abs_nonneg (4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2)]
            have h5 : |(-5 * (n : ℝ) ^ 4 + 13 * (n : ℝ) ^ 3 - 16 * (n : ℝ) ^ 2 + 10 * (n : ℝ) - 3)| / |4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2| ≤
                  (70 * (n : ℝ) ^ 4) / |4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2| := by
              apply (div_le_div_iff_of_pos_right hden_pos).mpr
              linarith [h1]
            have h6 : (70 * (n : ℝ) ^ 4) / |4 * (n : ℝ) ^ 5 - 10 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2| ≤
                  (70 * (n : ℝ) ^ 4) / (n : ℝ) ^ 5 := by
              apply (div_le_div_iff_of_pos_left (by positivity) hden_pos (by positivity)).mpr
              linarith [h2]
            linarith [h5, h6]
          have h4 : 70 * (n : ℝ) ^ 4 / (n : ℝ) ^ 5 = 70 / (n : ℝ) := by
            field_simp
            ring
          linarith [h3, h4]
    apply squeeze_zero_norm h_bound
    have h_bound_tends : Filter.Tendsto bound Filter.atTop (nhds 0) := by
      have heq2 : ∀ᶠ n in Filter.atTop, bound n = 70 / (n : ℝ) := by
        apply Filter.eventually_atTop.mpr
        use 1
        intro n hn
        simp [bound]
        omega
      apply Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq2)
      have h1 : Filter.Tendsto (λ n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Filter.Tendsto (λ n : ℕ => (70 : ℝ) * (1 / (n : ℝ))) Filter.atTop (nhds ((70 : ℝ) * (0 : ℝ))) := by
        apply Filter.Tendsto.mul tendsto_const_nhds h1
      have h3 : (70 : ℝ) * (0 : ℝ) = (0 : ℝ) := mul_zero 70
      rw [h3] at h2
      have h4 : (λ n : ℕ => (70 : ℝ) * (1 / (n : ℝ))) = (λ n : ℕ => 70 / (n : ℝ)) := by
        funext n
        ring
      rw [h4] at h2
      exact h2
    exact h_bound_tends
  have h_tendsto1 : Filter.Tendsto (λ n : ℕ => polyRatio n) Filter.atTop (nhds 1) := by
    have h_eq : ∀ n : ℕ, polyRatio n = (polyRatio n - 1) + 1 := by
      intro n
      ring
    rw [funext h_eq]
    have h_add : Filter.Tendsto (λ n : ℕ => (polyRatio n - 1) + 1) Filter.atTop (nhds (0 + 1)) := by
      apply Filter.Tendsto.add
      · exact h_tendsto0
      · exact tendsto_const_nhds
    simpa using h_add
  exact h_tendsto1

end OCNLean
