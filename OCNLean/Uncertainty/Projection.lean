/-
# Projections from Subjective Opinions to Quantale Values

A *projection* maps a subjective opinion to a quantale value in a way that is
monotone in belief (at fixed base rate), antitone in uncertainty, sends a
canonical maximal-uncertainty opinion with base rate `0` to `⊥`, and sends full
belief to `⊤`.  It also records the *composition error* `ε(o₁,o₂)` that
witnesses the lax monoidality of the projection with respect to the paper
consensus.

The Gödel projection extracts the belief component `b`; the probabilistic
projection is the projected probability `b + a·u`; the Boolean projection is a
threshold predicate.  All three satisfy the abstract `Projection` axioms, with
the monotonicity axiom understood at a fixed base rate.
-/

import OCNLean.Quantale.Basic
import OCNLean.Quantale.Instances
import OCNLean.Uncertainty.Opinion
import Mathlib.Tactic

namespace OCNLean

universe u

/-- A projection of subjective opinions into a quantale `V`.

This is Definition 5.1 of the paper.  Instead of requiring a single syntactic
shape for “maximal uncertainty”, the class records a canonical *bottom opinion*
and *top opinion* whose projections are the lattice bottom and top.  Each of
the three concrete projections supplies its own canonical lifting: Gödel and
Boolean use `(0,0,1,a₀)` and `(1,0,0,a₀)`, while the probabilistic lifting uses
`(0,1,0,a₀)` and `(1,0,0,a₀)`. -/
class Projection (V : Type u) [Quantale V] where
  /-- The projection function. -/
  proj : SubjectiveOpinion → V
  /-- Monotone in belief and antitone in uncertainty/disbelief at a fixed base
  rate: more belief together with less uncertainty and less disbelief yields a
  larger projected value. -/
  mono {o1 o2 : SubjectiveOpinion}
    (hb : o1.b ≤ o2.b) (hu : o2.u ≤ o1.u) (hd : o1.d ≥ o2.d) (ha : o1.a = o2.a) : proj o1 ≤ proj o2
  /-- A canonical opinion whose projection is bottom. -/
  bottomOpinion : SubjectiveOpinion
  /-- A canonical opinion whose projection is top. -/
  topOpinion : SubjectiveOpinion
  /-- The canonical bottom opinion maps to bottom. -/
  bottomPreservation : proj bottomOpinion = ⊥
  /-- The canonical top opinion maps to top. -/
  topPreservation : proj topOpinion = ⊤

export Projection (proj bottomOpinion topOpinion bottomPreservation topPreservation)

variable {V : Type u} [Quantale V]

/-- The composition error of two opinions is the join of all quantale values
`v` such that the product of the projections is below the projection of the
consensus, up to `v`.

This is Definition 5.2 of the paper. -/
noncomputable def compError (P : Projection V) (o1 o2 : SubjectiveOpinion) : V :=
  sSup { v : V | proj o1 ⊗ proj o2 ⊗ v ≤ proj (paperConsensus o1) }

/-- By construction, the composition error witnesses the lax inequality
`proj o1 ⊗ proj o2 ⊗ ε(o1,o2) ≤ proj(o1 ⊕ o2)`. -/
lemma compError_lax (P : Projection V) (o1 o2 : SubjectiveOpinion) :
    proj o1 ⊗ proj o2 ⊗ compError P o1 o2 ≤ proj (paperConsensus o1) := by
  dsimp [compError]
  have h : proj o1 ⊗ proj o2 ⊗ sSup { v : V | proj o1 ⊗ proj o2 ⊗ v ≤ proj (paperConsensus o1) } =
           sSup ((fun v => proj o1 ⊗ proj o2 ⊗ v) '' { v | proj o1 ⊗ proj o2 ⊗ v ≤ proj (paperConsensus o1) }) := by
    rw [left_distrib_sSup]
  rw [h]
  apply sSup_le
  intro x hx
  rcases hx with ⟨v, hv, hvx⟩
  rw [← hvx]
  exact hv

section Instances

/-! ### Gödel projection

The Gödel projection simply extracts the belief value of the opinion. -/

def proj_G (o : SubjectiveOpinion) : UnitInterval :=
  ⟨o.b, o.nonneg_b, by nlinarith [o.sum_eq, o.nonneg_d, o.nonneg_u]⟩

section FuzzyProjection
noncomputable local instance : Quantale UnitInterval := FuzzyQuantale

/-- The Gödel projection is a `Projection` into the fuzzy quantale.

The canonical bottom/top opinions use base rate `1/2`; any fixed base rate would
work because `proj_G` depends only on belief. -/
noncomputable def FuzzyProjection : Projection UnitInterval where
  proj := proj_G
  mono {o1 o2} hb hu _hd _ha := by
    simp [proj_G]
    exact hb
  bottomOpinion := ⟨0, 0, 1, 1/2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  topOpinion := ⟨1, 0, 0, 1/2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  bottomPreservation := by
    apply Subtype.ext
    simp [proj_G]
  topPreservation := by
    apply Subtype.ext
    simp [proj_G]

end FuzzyProjection

/-!
### Probabilistic projection

The paper instantiates the probabilistic projection as `proj_Pi(ω) = b + a·u`,
the projected probability.  The abstract `Projection` instance below uses exactly
this formula.
-/

/-- The concrete probabilistic projection used in the paper: the projected
probability `b + a·u`. -/
def proj_Pi (o : SubjectiveOpinion) : UnitInterval :=
  ⟨projected o, by
    have h := projected_mem_Icc o
    simpa using h.1, by
    have h := projected_mem_Icc o
    simpa using h.2⟩

section ProbabilisticProjection
noncomputable local instance : Quantale UnitInterval := ProbabilisticQuantale

/-- The probabilistic projection is a `Projection` into the probabilistic
product quantale.

The canonical bottom opinion is `(0,1,0,a₀)` rather than `(0,0,1,a₀)`, because
`b + a·u` would otherwise yield `a` instead of `0`.  This matches the canonical
lifting `ψ_Π` used in the Galois-connection development. -/
noncomputable def ProbabilisticProjection : Projection UnitInterval where
  proj := proj_Pi
  mono {o1 o2} hb hu hd ha := by
    simp [proj_Pi, projected, ha]
    have h1 : o2.b = o1.b + (o1.d - o2.d) + (o1.u - o2.u) := by
      nlinarith [o1.sum_eq, o2.sum_eq]
    nlinarith [h1, hb, hu, hd, o1.rate_a.1, o1.rate_a.2]
  bottomOpinion := ⟨0, 1, 0, 1/2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  topOpinion := ⟨1, 0, 0, 1/2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  bottomPreservation := by
    apply Subtype.ext
    simp [proj_Pi, projected]
  topPreservation := by
    apply Subtype.ext
    simp [proj_Pi, projected]

end ProbabilisticProjection

/-! ### Boolean projection

The Boolean projection uses thresholds `θ_conv` and `ε_conv`: an opinion is
considered "believed" when its belief exceeds `θ_conv` and its uncertainty is
below `ε_conv`. -/

variable (θ_conv ε_conv : ℝ)

noncomputable def proj_B (o : SubjectiveOpinion) : Bool :=
  if o.b > θ_conv then
    if o.u < ε_conv then true else false
  else false

/-- Threshold parameters for the Boolean projection.  We require
`θ_conv < 1` and `0 < ε_conv` so that full belief maps to `⊤`, and
`0 ≤ θ_conv`, `ε_conv ≤ 1` so that maximal uncertainty maps to `⊥`. -/
class BooleanProjectionParams (θ_conv ε_conv : ℝ) : Prop where
  theta_nonneg : 0 ≤ θ_conv
  theta_lt_one : θ_conv < 1
  eps_pos : 0 < ε_conv
  eps_le_one : ε_conv ≤ 1

section BoolProjection
variable [BooleanProjectionParams θ_conv ε_conv]

/-- The Boolean projection is a `Projection` into the Boolean quantale.

As for the Gödel projection, the base rate of the canonical bottom/top opinions
is irrelevant because `proj_B` does not use it. -/
noncomputable def BoolProjection : Projection Bool where
  proj := proj_B θ_conv ε_conv
  mono {o1 o2} hb hu _hd _ha := by
    simp only [proj_B]
    split_ifs
    all_goals
      first | apply le_refl | apply bot_le | exfalso; linarith
  bottomOpinion := ⟨0, 0, 1, 1/2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  topOpinion := ⟨1, 0, 0, 1/2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  bottomPreservation := by
    simp only [proj_B]
    let params := inferInstanceAs (BooleanProjectionParams θ_conv ε_conv)
    have h1 : ¬((0 : ℝ) > θ_conv) := by
      have : 0 ≤ θ_conv := params.theta_nonneg
      linarith
    have h2 : ¬((1 : ℝ) < ε_conv) := by
      have : ε_conv ≤ 1 := params.eps_le_one
      linarith
    simp [h1, h2]
  topPreservation := by
    simp only [proj_B]
    let params := inferInstanceAs (BooleanProjectionParams θ_conv ε_conv)
    have h1 : (1 : ℝ) > θ_conv := params.theta_lt_one
    have h2 : (0 : ℝ) < ε_conv := params.eps_pos
    simp [h1, h2]

end BoolProjection

end Instances

section BooleanMonoidalityCounterexample

/-! ### Boolean projection is not a lax monoidal homomorphism

The paper no longer claims exact monoidality for the Boolean projection, because
it fails in general.  We exhibit parameters `θ_conv = 0.6`, `ε_conv = 0.5` and an
opinion `ω = (0.55, 0, 0.45, 0.5)` for which `proj_B(ω) = false` but
`proj_B(ω ⊕ ω) = true`. -/

lemma bool_not_lax_monoidal :
    ∃ (θ_conv ε_conv : ℝ) (o : SubjectiveOpinion),
      BooleanProjectionParams θ_conv ε_conv ∧
      o.d = 0 ∧
      proj_B θ_conv ε_conv o = false ∧
      proj_B θ_conv ε_conv (paperConsensus o) = true := by
  use (0.6 : ℝ), (0.5 : ℝ)
  use ⟨0.55, 0, 0.45, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  constructor
  · -- Verify BooleanProjectionParams.
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  constructor
  · -- d = 0.
    norm_num
  constructor
  · -- proj_B(ω) = false because 0.55 ≯ 0.6.
    norm_num [proj_B]
  · -- proj_B(ω ⊕ ω) = true.
    have h_b : (paperConsensus ⟨0.55, 0, 0.45, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).b
        = (0.55 : ℝ) ^ 2 / ((0.55 : ℝ) ^ 2 + (0.45 : ℝ) ^ 2 / 2) := by
      simp [paperConsensus]
      norm_num
    have h_u : (paperConsensus ⟨0.55, 0, 0.45, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).u
        = ((0.45 : ℝ) ^ 2 / 2) / ((0.55 : ℝ) ^ 2 + (0.45 : ℝ) ^ 2 / 2) := by
      simp [paperConsensus]
      norm_num
    simp [proj_B, h_b, h_u]
    all_goals norm_num [h_b, h_u]

end BooleanMonoidalityCounterexample

end OCNLean
