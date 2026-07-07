/-
# Information Orders and the Canonical Lifting

For each of the three projections we define an information order on subjective
opinions with a fixed base rate `a0` and prove that the canonical lifting
`ψ(v) = (v, 0, 1-v, a0)` is left adjoint to the projection.
-/

import OCNLean.Uncertainty.Opinion
import OCNLean.Uncertainty.Projection
import OCNLean.Quantale.Instances
import Mathlib.Tactic

namespace OCNLean

/- Fixed base rate used for the information orders. -/
variable (a0 : ℝ) (ha0 : 0 ≤ a0 ∧ a0 ≤ 1)

/-- Canonical lifting of a quantale value `v` to a subjective opinion with full
base-rate `a0`.  This is the lifting used for the Gödel and Boolean orders. -/
def psi (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) : SubjectiveOpinion where
  b := v
  d := 0
  u := 1 - v
  a := a0
  sum_eq := by linarith
  nonneg_b := hv.1
  nonneg_d := by norm_num
  nonneg_u := by linarith [hv.2]
  rate_a := ha0

/-- Lifting used for the probabilistic order.  Keeping the uncertainty at `0`
makes the projected probability of the lifting exactly `v`, which yields a
Galois connection with the probabilistic projection for opinions that share the
fixed base rate `a0`. -/
def psi_Pi (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) : SubjectiveOpinion where
  b := v
  d := 1 - v
  u := 0
  a := a0
  sum_eq := by linarith
  nonneg_b := hv.1
  nonneg_d := by linarith [hv.2]
  nonneg_u := by norm_num
  rate_a := ha0

section GodelOrder

/-! ### Gödel information order -/

/-- The Gödel information order: more belief and less uncertainty is larger. -/
def le_G (o1 o2 : SubjectiveOpinion) : Prop :=
  o1.b ≤ o2.b ∧ o2.u ≤ o1.u

/-- `ψ(v)` is left adjoint to the Gödel projection. -/
lemma psi_galois_Godel {v : ℝ} (hv : 0 ≤ v ∧ v ≤ 1) (o : SubjectiveOpinion) :
    le_G (psi a0 ha0 v hv) o ↔ v ≤ (proj_G o : ℝ) := by
  constructor
  · -- Forward: the conjunction implies `v ≤ o.b`.
    intro h
    simp [le_G, psi, proj_G] at h ⊢
    exact h.1
  · -- Backward: `v ≤ o.b` implies `o.u ≤ 1 - v` because `o.b + o.u ≤ 1`.
    intro hb
    simp [le_G, psi, proj_G] at hb ⊢
    constructor
    · exact hb
    · have h : o.b + o.u ≤ 1 := by nlinarith [o.sum_eq, o.nonneg_d]
      have h1 : o.u ≤ 1 - o.b := by linarith [h]
      have h2 : 1 - o.b ≤ 1 - v := by linarith [hb]
      linarith [h1, h2]

end GodelOrder

section ProbabilisticOrder

/-! ### Probabilistic information order -/

/-- The probabilistic information order compares projected probabilities with
the fixed base rate `a0`. -/
def le_Pi (o1 o2 : SubjectiveOpinion) : Prop :=
  o1.b + a0 * o1.u ≤ o2.b + a0 * o2.u

/-- `ψ_Pi(v)` is left adjoint to the probabilistic projection on opinions whose
base rate equals the fixed base rate `a0`.  The lifting has uncertainty `0`, so
its projected probability is exactly `v`; the information order therefore
compares `v` directly with `proj_Pi(o) = o.b + a0·o.u`. -/
lemma psi_galois_Probabilistic {v : ℝ} (hv : 0 ≤ v ∧ v ≤ 1) (o : SubjectiveOpinion)
    (ha0a : o.a = a0) :
    le_Pi a0 (psi_Pi a0 ha0 v hv) o ↔ v ≤ (proj_Pi o : ℝ) := by
  simp [le_Pi, psi_Pi, proj_Pi, projected, ha0a]

end ProbabilisticOrder

section BooleanOrder

/-! ### Boolean information order -/

variable (θ_conv ε_conv : ℝ) [BooleanProjectionParams θ_conv ε_conv]

/-- The Boolean information order is induced by the Boolean projection. -/
def le_B (o1 o2 : SubjectiveOpinion) : Prop :=
  proj_B θ_conv ε_conv o1 ≤ proj_B θ_conv ε_conv o2

/-- `ψ(v)` is left adjoint to the Boolean projection. -/
lemma psi_galois_Boolean (v : Bool) (o : SubjectiveOpinion) :
    le_B θ_conv ε_conv (psi a0 ha0 (if v then 1 else 0) (by cases v <;> norm_num)) o ↔
    v ≤ proj_B θ_conv ε_conv o := by
  let params := inferInstanceAs (BooleanProjectionParams θ_conv ε_conv)
  cases v with
  | false =>
      have h1 : ¬(0 : ℝ) > θ_conv := by linarith [params.theta_nonneg]
      have h2 : ¬(1 : ℝ) < ε_conv := by linarith [params.eps_le_one]
      simp [le_B, psi, proj_B, h1, h2]
  | true =>
      have h1 : (1 : ℝ) > θ_conv := params.theta_lt_one
      have h2 : (0 : ℝ) < ε_conv := params.eps_pos
      simp [le_B, psi, proj_B, h1, h2]

end BooleanOrder

section Uniqueness

/-! ### Uniqueness of the right adjoint

The projection is uniquely determined by the requirement that it preserves
bottom and top and is right adjoint to the canonical lifting. -/

/-- Any right adjoint to `ψ` that sends the lifting of `0` to `⊥` and the
lifting of `1` to `⊤` coincides with the Gödel projection on opinions of the
form `(b, 0, 1-b, a0)`.

The proof uses only the adjunction and the fact that `ψ` is order-preserving:
`b ≤ π(ψ(b))` from `le_G (ψ(b)) (ψ(b))`, and `π(ψ(b)) ≤ b` by applying the
adjunction with `v = π(ψ(b))` and `o = ψ(b)`.  The side condition
`π(ψ(b)) ≤ 1` follows because if `π(ψ(b)) > 1`, the adjunction applied with
`v = π(ψ(b))` already forces `b = 1`, whence `π(ψ(b)) = π(ψ(1)) = 1`. -/
lemma godel_right_adjoint_unique {π : SubjectiveOpinion → ℝ}
    (hadj : ∀ v o, (h1 : 0 ≤ v) → (h2 : v ≤ 1) → (le_G (psi a0 ha0 v ⟨h1, h2⟩) o ↔ v ≤ π o))
    (_hbot : π (psi a0 ha0 0 ⟨by norm_num, by norm_num⟩) = 0)
    (htop : π (psi a0 ha0 1 ⟨by norm_num, by norm_num⟩) = 1)
    (b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) :
    π (psi a0 ha0 b hb) = b := by
  set p := π (psi a0 ha0 b hb) with hp
  have h1 : b ≤ p := by
    have hle : le_G (psi a0 ha0 b hb) (psi a0 ha0 b hb) := by
      simp only [le_G, psi]
      constructor <;> linarith
    have := (hadj b (psi a0 ha0 b hb) hb.1 hb.2).mp hle
    simp [hp] at this
    linarith
  have hp_nonneg : 0 ≤ p := by
    have hle : le_G (psi a0 ha0 0 ⟨by norm_num, by norm_num⟩) (psi a0 ha0 b hb) := by
      simp only [le_G, psi]
      constructor
      · exact hb.1
      · linarith [hb.2]
    have := (hadj 0 (psi a0 ha0 b hb) (by norm_num) (by norm_num)).mp hle
    simp [hp] at this
    linarith
  have hp_le_one : p ≤ 1 := by
    have h_eq : le_G (psi a0 ha0 1 ⟨by norm_num, by norm_num⟩) (psi a0 ha0 b hb) ↔ 1 ≤ p := by
      apply hadj 1 (psi a0 ha0 b hb) (by norm_num) (by norm_num)
    have h_left : le_G (psi a0 ha0 1 ⟨by norm_num, by norm_num⟩) (psi a0 ha0 b hb) ↔ b = 1 := by
      simp only [le_G, psi]
      constructor
      · intro h
        linarith [h.1, h.2, hb.2]
      · intro h
        constructor <;> linarith [h]
    rw [h_left] at h_eq
    by_cases h : b = 1
    · have hpsi : psi a0 ha0 b hb = psi a0 ha0 1 ⟨by norm_num, by norm_num⟩ := by
        subst b
        rfl
      rw [hp, hpsi, htop]
      try norm_num
    · have : ¬(1 ≤ p) := by
        intro hle
        have := h_eq.mpr hle
        contradiction
      linarith
  have h5 : p ≤ b := by
    have hle : le_G (psi a0 ha0 p ⟨hp_nonneg, hp_le_one⟩) (psi a0 ha0 b hb) := by
      apply (hadj p (psi a0 ha0 b hb) hp_nonneg hp_le_one).mpr
      exact le_refl p
    simp only [le_G, psi] at hle
    exact hle.1
  linarith [h1, h5, hp]

/-- Any right adjoint to `ψ_Pi` coincides with the probabilistic projection
`proj_Pi` on opinions with base rate `a0`.

Because `ψ_Pi(v)` has uncertainty `0`, the adjunction reads
`v ≤ o.b + a0·o.u ↔ v ≤ π(o)` for every `v ∈ [0,1]`.  Hence `π(o)` must equal
`o.b + a0·o.u`.  The codomain of `π` is `UnitInterval`, so `π(o) ≤ 1` is built in. -/
lemma probabilistic_right_adjoint_unique {π : SubjectiveOpinion → UnitInterval}
    (hadj : ∀ v o, (h1 : 0 ≤ v) → (h2 : v ≤ 1) →
      (le_Pi a0 (psi_Pi a0 ha0 v ⟨h1, h2⟩) o ↔ v ≤ (π o : ℝ)))
    (_hbot : π (psi_Pi a0 ha0 0 ⟨by norm_num, by norm_num⟩) = ⊥)
    (_htop : π (psi_Pi a0 ha0 1 ⟨by norm_num, by norm_num⟩) = ⊤)
    (o : SubjectiveOpinion) (ha0a : o.a = a0) :
    (π o : ℝ) = o.b + a0 * o.u := by
  set p := (π o : ℝ) with hp
  have hp1 : 0 ≤ p := (π o).property.1
  have hp2 : p ≤ 1 := (π o).property.2
  have h1 : o.b + a0 * o.u ≤ p := by
    have hproj : o.b + a0 * o.u = projected o := by
      simp [projected, ha0a]
    have hle : le_Pi a0 (psi_Pi a0 ha0 (projected o)
      ⟨(projected_mem_Icc o).1, (projected_mem_Icc o).2⟩) o := by
      simp [le_Pi, psi_Pi, projected, ha0a]
    have := (hadj (projected o) o (projected_mem_Icc o).1 (projected_mem_Icc o).2).mp hle
    simp [hp, hproj] at this
    linarith
  have h5 : p ≤ o.b + a0 * o.u := by
    have hproj : o.b + a0 * o.u = projected o := by
      simp [projected, ha0a]
    have hle : le_Pi a0 (psi_Pi a0 ha0 p ⟨hp1, hp2⟩) o := by
      apply (hadj p o hp1 hp2).mpr
      exact le_refl p
    simp [le_Pi, psi_Pi, ha0a, hproj] at hle
    linarith
  linarith [h1, h5, hp]

/-- Any right adjoint to `ψ` coincides with the Boolean projection `proj_B`.

The Boolean order is induced by `proj_B`, and `proj_B(ψ(v)) = v` for
`v ∈ {0,1}`; hence the adjunction forces `π(o) = proj_B(o)`. -/
lemma boolean_right_adjoint_unique {π : SubjectiveOpinion → Bool}
    (θ_conv ε_conv : ℝ) [BooleanProjectionParams θ_conv ε_conv]
    (hadj : ∀ v o, (le_B θ_conv ε_conv (psi a0 ha0 (if v then 1 else 0)
      (by cases v <;> norm_num)) o ↔ v ≤ π o))
    (_hbot : π (psi a0 ha0 0 ⟨by norm_num, by norm_num⟩) = false)
    (_htop : π (psi a0 ha0 1 ⟨by norm_num, by norm_num⟩) = true)
    (o : SubjectiveOpinion) :
    π o = proj_B θ_conv ε_conv o := by
  cases h : proj_B θ_conv ε_conv o with
  | false =>
      have hpsi1 : proj_B θ_conv ε_conv (psi a0 ha0 1 ⟨by norm_num, by norm_num⟩) = true := by
        let params := inferInstanceAs (BooleanProjectionParams θ_conv ε_conv)
        simp [proj_B, psi]
        constructor
        · exact params.theta_lt_one
        · exact params.eps_pos
      have hle : le_B θ_conv ε_conv (psi a0 ha0 1 ⟨by norm_num, by norm_num⟩) o ↔
          true ≤ π o := by apply hadj 1 o
      have h_left : le_B θ_conv ε_conv (psi a0 ha0 1 ⟨by norm_num, by norm_num⟩) o = false := by
        simp [le_B, hpsi1, h]
      simp [h_left] at hle
      have hpi : π o = false := by
        cases hπ : π o with
        | false => rfl
        | true =>
            exfalso
            have h' : true < true := by
              rw [hπ] at hle
              exact hle
            have : ¬(true < true) := by decide
            contradiction
      exact hpi
  | true =>
      have hpsi1 : proj_B θ_conv ε_conv (psi a0 ha0 1 ⟨by norm_num, by norm_num⟩) = true := by
        let params := inferInstanceAs (BooleanProjectionParams θ_conv ε_conv)
        simp [proj_B, psi]
        constructor
        · exact params.theta_lt_one
        · exact params.eps_pos
      have hle : le_B θ_conv ε_conv (psi a0 ha0 1 ⟨by norm_num, by norm_num⟩) o ↔
          true ≤ π o := by apply hadj 1 o
      have h_left : le_B θ_conv ε_conv (psi a0 ha0 1 ⟨by norm_num, by norm_num⟩) o = true := by
        simp [le_B, hpsi1, h]
      simp [h_left] at hle
      have hpi : π o = true := by
        cases hπ : π o with
        | false =>
            exfalso
            have h' : true ≤ false := by
              rw [hπ] at hle
              exact hle
            have : ¬(true ≤ false) := by decide
            contradiction
        | true => rfl
      exact hpi

end Uniqueness

end OCNLean
