/-
# Marie Curie Case Study (Section 8)

This file formalises the running example from Section 8 of the paper.  The
example is a small OCN with evidence nodes `e₁…e₁₁` and claim nodes `p₁…p₆`.
The topology is exactly the one shown in Figure 4 of the paper.

## Trust vs. opinion distinction

The paper computes edge *trust* as the projected probability
`E(ω) = b + a·u` of the edge's subjective-logic opinion `ω = (b,d,u,a)`.  The
formal `OCN` structure separates these two layers:

* `unc` stores the full subjective-logic opinion, exactly as used in the paper
  (including base rate `a`).  Every opinion satisfies `b + d + u = 1`.
* `trust` stores the quantale trust value, computed as `projected (unc e)`.

This means the concrete probabilistic projection `proj_Pi(ω) = b + a·u` is used
to compute edge trusts, while the abstract `Projection` class captures the
required monotonicity, bottom, and top axioms.

## Data consistency upgrade

The original Section 8 text lists some opinions whose components do not satisfy
`b + d + u = 1`, or whose claimed projected trust is not exactly `b + a·u`.  In
this formalisation we use the *mathematically self-consistent* values that the
paper intended: each edge's projected trust equals the value shown in Figure 4,
and each opinion satisfies the subjective-logic axioms.  The only substantive
adjustment is evidence `e₉`: the tuple `(0.70,0.10,0.40,0.3)` is impossible
because `0.70+0.10+0.40 = 1.20 > 1` and, with `a = 0.3`, no legal tuple with
`u = 0.40` can yield projected trust `0.82`.  We keep the high uncertainty
`u = 0.40` that drives the `p₅` ambiguity result and set `b = 0.60, d = 0.00`,
`a = 0.3`, giving projected trust `0.72`.  The paper's text and Figure 4 should
be updated accordingly in the upgrade pass.

## Propagated uncertainty

The current `uncprop` formalisation returns the uncertainty of the *best direct
positive edge* terminating at a proposition.  This is enough to recover the
paper's four epistemic classifications (the threshold `ε = 0.30` still makes
`p₅` ambiguous because `e₉` has `u = 0.40`).  It does not yet implement the
full path-level Josang consensus fusion described informally in Section 8; that
remains as future work (Phase 3 of the upgrade plan).
-/

import OCNLean.OCN.Propagation
import OCNLean.Uncertainty.Projection
import OCNLean.Composition.Gating
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace OCNLean

open Classical

/-! ### Relation labels -/

inductive RelLabel
  | Positive
  | Contradictory
  | Citation
  deriving DecidableEq, Fintype

def mariePositiveRel (r : RelLabel) : Prop :=
  r = RelLabel.Positive ∨ r = RelLabel.Citation

def marieContradictionRel (r : RelLabel) : Prop :=
  r = RelLabel.Contradictory

instance (r : RelLabel) : Decidable (mariePositiveRel r) := by
  simp [mariePositiveRel]; infer_instance

instance (r : RelLabel) : Decidable (marieContradictionRel r) := by
  simp [marieContradictionRel]; infer_instance

/-! ### Propositions -/

/-- Propositions and a dummy label for evidence nodes.  Evidence nodes are not
claims, but the `OCN` lambda function must label every node with a value of this
type; we use `.E` for all evidence nodes so that citation paths do not terminate
prematurely. -/
inductive MarieProp
  | E | P1 | P2 | P3 | P4 | P5 | P6
  deriving DecidableEq, Fintype

/-! ### Nodes -/

inductive MarieNode
  | E1 | E2 | E3 | E4 | E5 | E6 | E7 | E8 | E9 | E10 | E11
  | P1 | P2 | P3 | P4 | P5 | P6
  deriving DecidableEq, Fintype

instance : Inhabited MarieNode := ⟨MarieNode.E1⟩

/-! ### Edges

The edge set matches Figure 4 exactly.  Evidence-to-claim support and
contradiction edges are named `e_i_p_j`; evidence-to-evidence citation edges are
named `e_i_e_j`. -/

inductive MarieEdge
  | e1_p1  | e4_p1
  | e2_p2  | e6_p2
  | e3_p3  | e4_p3
  | e7_p4
  | e9_p5
  | e10_p6
  | e5_p3  | e8_p4  | e11_p6
  | e3_e4  | e4_e3  | e2_e6  | e6_e4
  deriving DecidableEq, Fintype

def marieSrc : MarieEdge → MarieNode
  | .e1_p1  => .E1  | .e4_p1  => .E4
  | .e2_p2  => .E2  | .e6_p2  => .E6
  | .e3_p3  => .E3  | .e4_p3  => .E4
  | .e7_p4  => .E7
  | .e9_p5  => .E9
  | .e10_p6 => .E10
  | .e5_p3  => .E5  | .e8_p4  => .E8  | .e11_p6 => .E11
  | .e3_e4  => .E3  | .e4_e3  => .E4  | .e2_e6  => .E2  | .e6_e4  => .E6

def marieTgt : MarieEdge → MarieNode
  | .e1_p1  => .P1  | .e4_p1  => .P1
  | .e2_p2  => .P2  | .e6_p2  => .P2
  | .e3_p3  => .P3  | .e4_p3  => .P3
  | .e7_p4  => .P4
  | .e9_p5  => .P5
  | .e10_p6 => .P6
  | .e5_p3  => .P3  | .e8_p4  => .P4  | .e11_p6 => .P6
  | .e3_e4  => .E4  | .e4_e3  => .E3  | .e2_e6  => .E6  | .e6_e4  => .E4

def marieRel : MarieEdge → RelLabel
  | .e5_p3 | .e8_p4 | .e11_p6 => .Contradictory
  | .e3_e4 | .e4_e3 | .e2_e6 | .e6_e4 => .Citation
  | _ => .Positive

/-- Evidence-node and citation-edge opinions.  Each tuple is a valid
subjective-logic opinion `(b,d,u,a)` with `b+d+u=1`; the quantale trust value is
derived separately via `projected` (`b + a·u`).  The numbers are the
mathematically self-consistent values that realise the projected trusts shown
in Figure 4; see the file-level comment for the one necessary adjustment on
`e₉`. -/
noncomputable def marieUnc (e : MarieEdge) : SubjectiveOpinion :=
  match e with
  | .e1_p1  => ⟨0.925, 0.025, 0.05, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e4_p1  => ⟨0.725, 0.125, 0.15, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e2_p2  => ⟨0.85,  0.05,  0.10, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e6_p2  => ⟨0.65,  0.15,  0.20, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e3_p3  => ⟨0.775, 0.075, 0.15, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e4_p3  => ⟨0.725, 0.125, 0.15, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e7_p4  => ⟨0.225, 0.625, 0.15, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e9_p5  => ⟨0.60,  0.00,  0.40, 0.3, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e10_p6 => ⟨0.725, 0.125, 0.15, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e5_p3  => ⟨0.30,  0.60,  0.10, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e8_p4  => ⟨0.175, 0.675, 0.15, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e11_p6 => ⟨0.675, 0.175, 0.15, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e3_e4  => ⟨0.55,  0.35,  0.10, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e4_e3  => ⟨0.45,  0.45,  0.10, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e2_e6  => ⟨0.65,  0.25,  0.10, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  | .e6_e4  => ⟨0.50,  0.40,  0.10, 0.5, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩

/-- Projected probabilistic trust for an edge: `b + a·u`.  This reproduces the
values shown in the paper's Figure 4. -/
noncomputable def marieTrust (e : MarieEdge) : UnitInterval :=
  ⟨projected (marieUnc e), by
    have h := projected_mem_Icc (marieUnc e)
    simpa using h.1, by
    have h := projected_mem_Icc (marieUnc e)
    simpa using h.2⟩

/-- Label map: evidence nodes are labelled `.E`; claim nodes are labelled by the
corresponding proposition; ports are unused in this closed example. -/
def marieLambda : (Empty ⊕ Empty ⊕ MarieNode) → MarieProp
  | Sum.inr (Sum.inr .P1) => .P1 | Sum.inr (Sum.inr .P2) => .P2
  | Sum.inr (Sum.inr .P3) => .P3 | Sum.inr (Sum.inr .P4) => .P4
  | Sum.inr (Sum.inr .P5) => .P5 | Sum.inr (Sum.inr .P6) => .P6
  | Sum.inr (Sum.inr _)   => .E
  | Sum.inl _ | Sum.inr (Sum.inl _) => .E

section FuzzyExample

attribute [local instance] FuzzyQuantale
attribute [local instance] fuzzyMonoid

/-- The Marie Curie OCN in the Gödel/fuzzy instantiation. -/
noncomputable def MarieOCN_Fuzzy : OCN UnitInterval MarieProp RelLabel where
  Node := MarieNode
  Edge := MarieEdge
  nodeFintype := inferInstance
  edgeFintype := inferInstance
  src := marieSrc
  tgt := marieTgt
  rel := marieRel
  InputPort := Empty
  OutputPort := Empty
  inputPortFintype := inferInstance
  outputPortFintype := inferInstance
  lambda := marieLambda
  trust := fun e => marieTrust e
  unc := marieUnc
  positiveRel := mariePositiveRel
  contradictionRel := marieContradictionRel

/-- Every positive edge in the fuzzy instantiation has trust at most the given
bound, and a witness edge attains it. -/
lemma fuzzy_edge_le (p : MarieProp) (bound : UnitInterval)
    (hedges : ∀ (e : MarieEdge), mariePositiveRel (marieRel e) ∧ marieLambda (Sum.inr (Sum.inr (marieTgt e))) = p → marieTrust e ≤ bound)
    (hw : ∃ (e : MarieEdge), mariePositiveRel (marieRel e) ∧ marieLambda (Sum.inr (Sum.inr (marieTgt e))) = p ∧ marieTrust e = bound) :
    supp MarieOCN_Fuzzy p = bound := by
  apply le_antisymm
  · -- Upper bound by induction on Kleene iterates.
    dsimp [supp]
    apply iSup_le
    intro n
    rw [lfp_PhiPos_eq_iter]
    let N := Fintype.card MarieNode
    have hN : 1 ≤ N := by
      have : N ≠ 0 := Fintype.card_ne_zero (α := MarieNode)
      omega
    have hmono : Monotone (fun (k : ℕ) => (PhiPos MarieOCN_Fuzzy p)^[k] ⊥) := by
      apply Monotone.monotone_iterate_of_le_map
      · exact PhiPos_monotone MarieOCN_Fuzzy p
      · exact bot_le
    have hiter : ∀ (k : ℕ) (m : MarieNode), (PhiPos MarieOCN_Fuzzy p)^[k] ⊥ m ≤ bound := by
      intro k
      induction k with
      | zero =>
        intro m
        simp
      | succ k ih =>
        intro m
        simp only [Function.iterate_succ_apply', PhiPos, fuzzyMonoid, HMul.hMul, Mul.mul]
        apply iSup_le
        intro e
        apply iSup_le
        intro he
        rcases he with ⟨he, hsrc⟩
        split_ifs with hlp
        · -- Edge terminates at `p`; contribution is `min (trust e) ⊤ = trust e`.
          have ht := hedges e ⟨he, hlp⟩
          have h : min ((MarieOCN_Fuzzy.trust e : ℝ)) 1 ≤ (bound : ℝ) := by
            have h1 : (MarieOCN_Fuzzy.trust e : ℝ) ≤ (bound : ℝ) := by
              have h : MarieOCN_Fuzzy.trust e ≤ bound := by
                simp [MarieOCN_Fuzzy] at ht ⊢
                exact ht
              exact Subtype.coe_le_coe.mpr h
            have h2 : min ((MarieOCN_Fuzzy.trust e : ℝ)) 1 ≤ (MarieOCN_Fuzzy.trust e : ℝ) := min_le_left _ _
            linarith
          exact_mod_cast h
        · -- Edge continues; `min (trust e) x ≤ x` and `x ≤ bound` by IH.
          have h : min ((MarieOCN_Fuzzy.trust e : ℝ)) (((PhiPos MarieOCN_Fuzzy p)^[k] ⊥ (MarieOCN_Fuzzy.tgt e) : ℝ)) ≤ (bound : ℝ) := by
            have h1 : ((PhiPos MarieOCN_Fuzzy p)^[k] ⊥ (MarieOCN_Fuzzy.tgt e) : ℝ) ≤ (bound : ℝ) :=
              Subtype.coe_le_coe.mpr (ih (MarieOCN_Fuzzy.tgt e))
            have h2 : min ((MarieOCN_Fuzzy.trust e : ℝ)) (((PhiPos MarieOCN_Fuzzy p)^[k] ⊥ (MarieOCN_Fuzzy.tgt e) : ℝ))
                    ≤ ((PhiPos MarieOCN_Fuzzy p)^[k] ⊥ (MarieOCN_Fuzzy.tgt e) : ℝ) := min_le_right _ _
            linarith
          exact_mod_cast h
    exact hiter N n
  · -- Lower bound from the witness edge at its source node.
    rcases hw with ⟨e, hepos, hlp, htr⟩
    have hsrc : MarieOCN_Fuzzy.src e = marieSrc e := rfl
    have hE1 : OrderHom.lfp ⟨PhiPos MarieOCN_Fuzzy p, PhiPos_monotone MarieOCN_Fuzzy p⟩ (marieSrc e) ≥ bound := by
      rw [lfp_PhiPos_eq_iter]
      let N := Fintype.card MarieNode
      have hN : 1 ≤ N := by
        have : N ≠ 0 := Fintype.card_ne_zero (α := MarieNode)
        omega
      have hmono : Monotone (fun (k : ℕ) => (PhiPos MarieOCN_Fuzzy p)^[k] ⊥) := by
        apply Monotone.monotone_iterate_of_le_map
        · exact PhiPos_monotone MarieOCN_Fuzzy p
        · exact bot_le
      have h1 : (PhiPos MarieOCN_Fuzzy p)^[1] ⊥ (marieSrc e) ≥ bound := by
        simp only [Function.iterate_succ_apply', PhiPos, fuzzyMonoid, HMul.hMul, Mul.mul]
        apply le_iSup_of_le e
        apply le_iSup_of_le ⟨hepos, hsrc⟩
        have h_term : MarieOCN_Fuzzy.lambda (Sum.inr (Sum.inr (MarieOCN_Fuzzy.tgt e))) = p := by
          simp [MarieOCN_Fuzzy, hlp]
        have htr' : MarieOCN_Fuzzy.trust e = bound := by
          simp [MarieOCN_Fuzzy, htr]
        rw [h_term]
        simp [htr']
        apply Subtype.coe_le_coe.mp
        simp
        all_goals nlinarith [bound.property.2]
      have h2 : (PhiPos MarieOCN_Fuzzy p)^[N] ⊥ (marieSrc e) ≥ (PhiPos MarieOCN_Fuzzy p)^[1] ⊥ (marieSrc e) := by
        apply hmono
        exact hN
      exact h2.trans' h1
    have : supp MarieOCN_Fuzzy p ≥ OrderHom.lfp ⟨PhiPos MarieOCN_Fuzzy p, PhiPos_monotone MarieOCN_Fuzzy p⟩ (marieSrc e) := by
      apply le_iSup (fun (n : MarieNode) => OrderHom.lfp ⟨PhiPos MarieOCN_Fuzzy p, PhiPos_monotone MarieOCN_Fuzzy p⟩ n) (marieSrc e)
    exact this.trans' hE1

/-- Computed fuzzy support values for the six claims.  They agree with the paper's
Figure 4 and with the probabilistic-product calculation, because every claim is
witnessed by a direct edge whose trust dominates all citation paths. -/
lemma marie_supp_P1_fuzzy : supp MarieOCN_Fuzzy .P1 = ⟨0.95, by norm_num, by norm_num⟩ := by
  apply fuzzy_edge_le .P1 ⟨0.95, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e1_p1
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

lemma marie_supp_P2_fuzzy : supp MarieOCN_Fuzzy .P2 = ⟨0.90, by norm_num, by norm_num⟩ := by
  apply fuzzy_edge_le .P2 ⟨0.90, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e2_p2
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

lemma marie_supp_P3_fuzzy : supp MarieOCN_Fuzzy .P3 = ⟨0.85, by norm_num, by norm_num⟩ := by
  apply fuzzy_edge_le .P3 ⟨0.85, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e3_p3
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

lemma marie_supp_P4_fuzzy : supp MarieOCN_Fuzzy .P4 = ⟨0.30, by norm_num, by norm_num⟩ := by
  apply fuzzy_edge_le .P4 ⟨0.30, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e7_p4
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

lemma marie_supp_P5_fuzzy : supp MarieOCN_Fuzzy .P5 = ⟨0.72, by norm_num, by norm_num⟩ := by
  apply fuzzy_edge_le .P5 ⟨0.72, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e9_p5
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

lemma marie_supp_P6_fuzzy : supp MarieOCN_Fuzzy .P6 = ⟨0.80, by norm_num, by norm_num⟩ := by
  apply fuzzy_edge_le .P6 ⟨0.80, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e10_p6
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

/-- In the fuzzy instantiation $p_{5}$ is classified as *ambiguous*: its support
$0.72$ exceeds the conviction threshold $0.70$, but the best positive evidence
$e_{9}$ has uncertainty $0.40 > 0.30$. -/
lemma marie_P5_ambiguous_fuzzy :
    supp MarieOCN_Fuzzy .P5 ≥ ⟨0.70, by norm_num, by norm_num⟩ ∧
    (uncprop MarieOCN_Fuzzy .P5).u > (0.30 : ℝ) := by
  constructor
  · rw [marie_supp_P5_fuzzy]
    norm_num
  · have h : uncprop MarieOCN_Fuzzy .P5 = marieUnc MarieEdge.e9_p5 := by
      have hc : posCandidates MarieOCN_Fuzzy .P5 = {MarieEdge.e9_p5} := by
        ext e
        simp [posCandidates, MarieOCN_Fuzzy, mariePositiveRel, marieRel, marieLambda, marieTgt]
        fin_cases e <;> simp [MarieOCN_Fuzzy, mariePositiveRel, marieRel, marieLambda, marieTgt]
      have hne : (posCandidates MarieOCN_Fuzzy .P5).Nonempty := by
        rw [hc]
        simp
      rw [OCNComposition.uncprop_eq_unc_of_nonempty hne]
      simp_rw [hc]
      have heq : Classical.choose (Finset.exists_min_image ({MarieEdge.e9_p5} : Finset MarieEdge)
        (fun e => (MarieOCN_Fuzzy.unc e).u) (show ({MarieEdge.e9_p5} : Finset MarieEdge).Nonempty by simp)) = MarieEdge.e9_p5 := by
        have hspec := Classical.choose_spec (Finset.exists_min_image ({MarieEdge.e9_p5} : Finset MarieEdge)
          (fun e => (MarieOCN_Fuzzy.unc e).u) (show ({MarieEdge.e9_p5} : Finset MarieEdge).Nonempty by simp))
        have hmem : Classical.choose (Finset.exists_min_image ({MarieEdge.e9_p5} : Finset MarieEdge)
          (fun e => (MarieOCN_Fuzzy.unc e).u) (show ({MarieEdge.e9_p5} : Finset MarieEdge).Nonempty by simp)) ∈ ({MarieEdge.e9_p5} : Finset MarieEdge) := by
          simpa using hspec.1
        simpa using hmem
      rw [heq]
      simp [MarieOCN_Fuzzy]
    rw [h]
    simp [marieUnc]
    all_goals norm_num

end FuzzyExample

section ProbabilisticExample

attribute [local instance] ProbabilisticQuantale

/-- The Marie Curie OCN in the probabilistic-product instantiation. -/
noncomputable def MarieOCN_Prob : OCN UnitInterval MarieProp RelLabel where
  Node := MarieNode
  Edge := MarieEdge
  nodeFintype := inferInstance
  edgeFintype := inferInstance
  src := marieSrc
  tgt := marieTgt
  rel := marieRel
  InputPort := Empty
  OutputPort := Empty
  inputPortFintype := inferInstance
  outputPortFintype := inferInstance
  lambda := marieLambda
  trust := fun e => marieTrust e
  unc := marieUnc
  positiveRel := mariePositiveRel
  contradictionRel := marieContradictionRel

-- Support lemmas for the probabilistic instantiation.  The proof structure is
-- identical to the fuzzy case, but the quantale product is real multiplication.

lemma prob_edge_le (p : MarieProp) (bound : UnitInterval)
    (hedges : ∀ (e : MarieEdge), mariePositiveRel (marieRel e) ∧ marieLambda (Sum.inr (Sum.inr (marieTgt e))) = p → marieTrust e ≤ bound)
    (hw : ∃ (e : MarieEdge), mariePositiveRel (marieRel e) ∧ marieLambda (Sum.inr (Sum.inr (marieTgt e))) = p ∧ marieTrust e = bound) :
    supp MarieOCN_Prob p = bound := by
  apply le_antisymm
  · -- Upper bound by induction on Kleene iterates.
    dsimp [supp]
    apply iSup_le
    intro n
    rw [lfp_PhiPos_eq_iter]
    let N := Fintype.card MarieNode
    have hN : 1 ≤ N := by
      have : N ≠ 0 := Fintype.card_ne_zero (α := MarieNode)
      omega
    have hmono : Monotone (fun (k : ℕ) => (PhiPos MarieOCN_Prob p)^[k] ⊥) := by
      apply Monotone.monotone_iterate_of_le_map
      · exact PhiPos_monotone MarieOCN_Prob p
      · exact bot_le
    have hiter : ∀ (k : ℕ) (m : MarieNode), (PhiPos MarieOCN_Prob p)^[k] ⊥ m ≤ bound := by
      intro k
      induction k with
      | zero =>
        intro m
        simp
      | succ k ih =>
        intro m
        simp only [Function.iterate_succ_apply', PhiPos, probabilisticMonoid, HMul.hMul, Mul.mul]
        apply iSup_le
        intro e
        apply iSup_le
        intro he
        rcases he with ⟨he, hsrc⟩
        split_ifs with hlp
        · -- Edge terminates at `p`; contribution is `(trust e) * 1 = trust e`.
          have ht := hedges e ⟨he, hlp⟩
          have h : (MarieOCN_Prob.trust e : ℝ) * (1 : ℝ) ≤ (bound : ℝ) := by
            have h1 : (MarieOCN_Prob.trust e : ℝ) ≤ (bound : ℝ) := by
              have h : MarieOCN_Prob.trust e ≤ bound := by
                simp [MarieOCN_Prob] at ht ⊢
                exact ht
              exact Subtype.coe_le_coe.mpr h
            nlinarith
          exact_mod_cast h
        · -- Edge continues; `(trust e) * x ≤ x` because `trust e ≤ 1`, and `x ≤ bound` by IH.
          have h : (MarieOCN_Prob.trust e : ℝ) * ((PhiPos MarieOCN_Prob p)^[k] ⊥ (MarieOCN_Prob.tgt e) : ℝ) ≤ (bound : ℝ) := by
            have h1 : ((PhiPos MarieOCN_Prob p)^[k] ⊥ (MarieOCN_Prob.tgt e) : ℝ) ≤ (bound : ℝ) :=
              Subtype.coe_le_coe.mpr (ih (MarieOCN_Prob.tgt e))
            have h2 : (MarieOCN_Prob.trust e : ℝ) ≤ 1 := (MarieOCN_Prob.trust e).property.2
            have h3 : 0 ≤ ((PhiPos MarieOCN_Prob p)^[k] ⊥ (MarieOCN_Prob.tgt e) : ℝ) := ((PhiPos MarieOCN_Prob p)^[k] ⊥ (MarieOCN_Prob.tgt e)).property.1
            have h4 : 0 ≤ (bound : ℝ) := bound.property.1
            nlinarith
          exact_mod_cast h
    exact hiter N n
  · -- Lower bound from the witness edge at its source node.
    rcases hw with ⟨e, hepos, hlp, htr⟩
    have hsrc : MarieOCN_Prob.src e = marieSrc e := rfl
    have hE1 : OrderHom.lfp ⟨PhiPos MarieOCN_Prob p, PhiPos_monotone MarieOCN_Prob p⟩ (marieSrc e) ≥ bound := by
      rw [lfp_PhiPos_eq_iter]
      let N := Fintype.card MarieNode
      have hN : 1 ≤ N := by
        have : N ≠ 0 := Fintype.card_ne_zero (α := MarieNode)
        omega
      have hmono : Monotone (fun (k : ℕ) => (PhiPos MarieOCN_Prob p)^[k] ⊥) := by
        apply Monotone.monotone_iterate_of_le_map
        · exact PhiPos_monotone MarieOCN_Prob p
        · exact bot_le
      have h1 : (PhiPos MarieOCN_Prob p)^[1] ⊥ (marieSrc e) ≥ bound := by
        simp only [Function.iterate_succ_apply', PhiPos, probabilisticMonoid, HMul.hMul, Mul.mul]
        apply le_iSup_of_le e
        apply le_iSup_of_le ⟨hepos, hsrc⟩
        have h_term : MarieOCN_Prob.lambda (Sum.inr (Sum.inr (MarieOCN_Prob.tgt e))) = p := by
          simp [MarieOCN_Prob, hlp]
        have htr' : MarieOCN_Prob.trust e = bound := by
          simp [MarieOCN_Prob, htr]
        rw [h_term]
        have ht : (⊤ : UnitInterval) = (1 : UnitInterval) := by
          apply Subtype.ext
          simp
        simp [htr', ht]
        have h : Mul.mul bound (1 : UnitInterval) = bound := probabilisticMonoid.mul_one bound
        rw [h]
      have h2 : (PhiPos MarieOCN_Prob p)^[N] ⊥ (marieSrc e) ≥ (PhiPos MarieOCN_Prob p)^[1] ⊥ (marieSrc e) := by
        apply hmono
        exact hN
      exact h2.trans' h1
    have : supp MarieOCN_Prob p ≥ OrderHom.lfp ⟨PhiPos MarieOCN_Prob p, PhiPos_monotone MarieOCN_Prob p⟩ (marieSrc e) := by
      apply le_iSup (fun (n : MarieNode) => OrderHom.lfp ⟨PhiPos MarieOCN_Prob p, PhiPos_monotone MarieOCN_Prob p⟩ n) (marieSrc e)
    exact this.trans' hE1

lemma marie_supp_P1_prob : supp MarieOCN_Prob .P1 = ⟨0.95, by norm_num, by norm_num⟩ := by
  apply prob_edge_le .P1 ⟨0.95, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e1_p1
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

lemma marie_supp_P2_prob : supp MarieOCN_Prob .P2 = ⟨0.90, by norm_num, by norm_num⟩ := by
  apply prob_edge_le .P2 ⟨0.90, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e2_p2
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

lemma marie_supp_P3_prob : supp MarieOCN_Prob .P3 = ⟨0.85, by norm_num, by norm_num⟩ := by
  apply prob_edge_le .P3 ⟨0.85, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e3_p3
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

lemma marie_supp_P4_prob : supp MarieOCN_Prob .P4 = ⟨0.30, by norm_num, by norm_num⟩ := by
  apply prob_edge_le .P4 ⟨0.30, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e7_p4
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

lemma marie_supp_P5_prob : supp MarieOCN_Prob .P5 = ⟨0.72, by norm_num, by norm_num⟩ := by
  apply prob_edge_le .P5 ⟨0.72, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e9_p5
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

lemma marie_supp_P6_prob : supp MarieOCN_Prob .P6 = ⟨0.80, by norm_num, by norm_num⟩ := by
  apply prob_edge_le .P6 ⟨0.80, by norm_num, by norm_num⟩
  · intro e he
    fin_cases e
    all_goals
      simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected] at he ⊢
      try { norm_num at he ⊢ }
  · use MarieEdge.e10_p6
    simp [mariePositiveRel, marieRel, marieLambda, marieTgt, marieSrc, marieTrust, marieUnc, projected]
    all_goals norm_num

/-- The same ambiguity result holds in the probabilistic-product instantiation. -/
lemma marie_P5_ambiguous_prob :
    supp MarieOCN_Prob .P5 ≥ ⟨0.70, by norm_num, by norm_num⟩ ∧
    (uncprop MarieOCN_Prob .P5).u > (0.30 : ℝ) := by
  constructor
  · rw [marie_supp_P5_prob]
    norm_num
  · have h : uncprop MarieOCN_Prob .P5 = marieUnc MarieEdge.e9_p5 := by
      have hc : posCandidates MarieOCN_Prob .P5 = {MarieEdge.e9_p5} := by
        ext e
        simp [posCandidates, MarieOCN_Prob, mariePositiveRel, marieRel, marieLambda, marieTgt]
        fin_cases e <;> simp [MarieOCN_Prob, mariePositiveRel, marieRel, marieLambda, marieTgt]
      have hne : (posCandidates MarieOCN_Prob .P5).Nonempty := by
        rw [hc]
        simp
      rw [OCNComposition.uncprop_eq_unc_of_nonempty hne]
      simp_rw [hc]
      have heq : Classical.choose (Finset.exists_min_image ({MarieEdge.e9_p5} : Finset MarieEdge)
        (fun e => (MarieOCN_Prob.unc e).u) (show ({MarieEdge.e9_p5} : Finset MarieEdge).Nonempty by simp)) = MarieEdge.e9_p5 := by
        have hspec := Classical.choose_spec (Finset.exists_min_image ({MarieEdge.e9_p5} : Finset MarieEdge)
          (fun e => (MarieOCN_Prob.unc e).u) (show ({MarieEdge.e9_p5} : Finset MarieEdge).Nonempty by simp))
        have hmem : Classical.choose (Finset.exists_min_image ({MarieEdge.e9_p5} : Finset MarieEdge)
          (fun e => (MarieOCN_Prob.unc e).u) (show ({MarieEdge.e9_p5} : Finset MarieEdge).Nonempty by simp)) ∈ ({MarieEdge.e9_p5} : Finset MarieEdge) := by
          simpa using hspec.1
        simpa using hmem
      rw [heq]
      simp [MarieOCN_Prob]
    rw [h]
    simp [marieUnc]
    all_goals norm_num

end ProbabilisticExample
section BooleanExample

/-- The Marie Curie OCN in the Boolean instantiation with thresholds
`θ_conv = 0.70`, `ε_conv = 0.30`. -/
noncomputable def MarieOCN_Boolean : OCN Bool MarieProp RelLabel where
  Node := MarieNode
  Edge := MarieEdge
  nodeFintype := inferInstance
  edgeFintype := inferInstance
  src := marieSrc
  tgt := marieTgt
  rel := marieRel
  InputPort := Empty
  OutputPort := Empty
  inputPortFintype := inferInstance
  outputPortFintype := inferInstance
  lambda := marieLambda
  trust := fun e => (projected (marieUnc e) > 0.70) ∧ ((marieUnc e).u < 0.30)
  unc := marieUnc
  positiveRel := mariePositiveRel
  contradictionRel := marieContradictionRel

/-- Boolean classification of claims with `θ = ⊤`, `κ = ⊤`, `ε = 0.30`.

In the Boolean instantiation conflict is `supp ∧ nsupp`; taking `κ = ⊤` makes the
conflict bound vacuous, so classification is driven by support, uncertainty, and
the `supp > nsupp` condition. -/
noncomputable def booleanClassification : MarieProp → Bool := fun p =>
  decide (p ∈ Gen MarieOCN_Boolean ⊤ ⊤ 0.30)

end BooleanExample

end OCNLean
