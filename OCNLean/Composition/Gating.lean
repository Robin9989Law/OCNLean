/-
# Composition and Gating of OCNs

This file defines composition of OCNs along a shared proposition and the
admissible generation set `Gen`.  It states and proves the composition lower
bound and the gating property: every generated proposition has sufficient
evidential support.
-/

import OCNLean.OCN.Propagation
import OCNLean.Uncertainty.Projection
import OCNLean.Uncertainty.DSBound
import OCNLean.Quantale.Instances
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Sum.Basic

namespace OCNLean

open Classical

universe u v w

variable {Rel : Type u} {V : Type v} [Quantale V] [IsNonInflationary V]
  {PropType : Type w} [Fintype PropType] [DecidableEq PropType]

/-- Composition of two OCNs along a shared proposition `q`.

Nodes and edges are disjoint-unions with the output/input interface ports
labelled `q` identified.  Trust, uncertainty, relation labels and node labels
are inherited component-wise. -/
structure OCNComposition (A B : OCN V PropType Rel) (q : PropType) where
  composed : OCN V PropType Rel
  node_left : A.Node → composed.Node
  node_right : B.Node → composed.Node
  edge_left : A.Edge → composed.Edge
  edge_right : B.Edge → composed.Edge
  node_left_inj : Function.Injective node_left
  node_right_inj : Function.Injective node_right
  edge_left_inj : Function.Injective edge_left
  edge_right_inj : Function.Injective edge_right
  src_left : ∀ e, composed.src (edge_left e) = node_left (A.src e)
  tgt_left : ∀ e, composed.tgt (edge_left e) = node_left (A.tgt e)
  src_right : ∀ e, composed.src (edge_right e) = node_right (B.src e)
  tgt_right : ∀ e, composed.tgt (edge_right e) = node_right (B.tgt e)
  trust_left : ∀ e, composed.trust (edge_left e) = A.trust e
  trust_right : ∀ e, composed.trust (edge_right e) = B.trust e
  rel_left : ∀ e, composed.rel (edge_left e) = A.rel e
  rel_right : ∀ e, composed.rel (edge_right e) = B.rel e
  unc_left : ∀ e, composed.unc (edge_left e) = A.unc e
  unc_right : ∀ e, composed.unc (edge_right e) = B.unc e
  lambda_left : ∀ n, composed.lambda (Sum.inr (Sum.inr (node_left n))) = A.lambda (Sum.inr (Sum.inr n))
  lambda_right : ∀ n, composed.lambda (Sum.inr (Sum.inr (node_right n))) = B.lambda (Sum.inr (Sum.inr n))
  positiveRel_left : ∀ r, composed.positiveRel r ↔ A.positiveRel r
  positiveRel_right : ∀ r, composed.positiveRel r ↔ B.positiveRel r
  contradictionRel_left : ∀ r, composed.contradictionRel r ↔ A.contradictionRel r
  contradictionRel_right : ∀ r, composed.contradictionRel r ↔ B.contradictionRel r

namespace OCNComposition

variable {A B : OCN V PropType Rel} {q : PropType} (comp : OCNComposition A B q)

/-- A path in `B` embeds into a path in the composite. -/
def mapPathRight {s t : B.Node} (path : Path B s t) : Path comp.composed (comp.node_right s) (comp.node_right t) :=
  ⟨path.1.map comp.edge_right, by
    rcases path with ⟨es, hp | hp⟩
    · -- empty path
      simp [hp]
    · -- non-empty path
      right
      refine ⟨?_, ?_, ?_⟩
      · -- chain condition
        rw [List.chain'_map]
        apply List.Chain'.imp _ hp.1
        intro e e' h
        rw [comp.tgt_right, comp.src_right]
        exact congr_arg comp.node_right h
      · -- head source
        rcases Option.map_eq_some_iff.1 hp.2.1 with ⟨e, he, rfl⟩
        simp [he, comp.src_right]
      · -- last target
        rcases Option.map_eq_some_iff.1 hp.2.2 with ⟨e, he, rfl⟩
        simp [he, comp.tgt_right]⟩

omit [IsNonInflationary V] [Fintype PropType] [DecidableEq PropType] in
@[simp]
lemma mapPathRight_edges {s t : B.Node} (path : Path B s t) :
    (comp.mapPathRight path).1 = path.1.map comp.edge_right := rfl

omit [IsNonInflationary V] [Fintype PropType] [DecidableEq PropType] in
/-- Embedding preserves path trust. -/
lemma mapPathRight_trust {s t : B.Node} (path : Path B s t) :
    pathTrust comp.composed (comp.mapPathRight path) = pathTrust B path := by
  simp [pathTrust, mapPathRight, Function.comp_def, comp.trust_right]

omit [IsNonInflationary V] [Fintype PropType] [DecidableEq PropType] in
/-- Embedding preserves the positive-terminated-path predicate. -/
lemma mapPositiveTerminatedRight {p : PropType} {s t : B.Node} {path : Path B s t}
    (h : IsPositiveTerminatedPath B p path) :
    IsPositiveTerminatedPath comp.composed p (comp.mapPathRight path) := by
  rcases h with ⟨hchain, hpos, hlp⟩
  refine ⟨?_, ?_, ?_⟩
  · -- chain
    simp [mapPathRight, List.chain'_map, Function.comp_def, comp.tgt_right, comp.src_right]
    apply List.Chain'.imp _ hchain
    intro e e' h
    exact congr_arg comp.node_right h
  · -- positive relation
    intro e he
    simp [mapPathRight, List.mem_map] at he ⊢
    rcases he with ⟨e', he', rfl⟩
    rw [comp.rel_right]
    rw [comp.positiveRel_right]
    exact hpos e' he'
  · -- target label
    simp [mapPathRight, comp.lambda_right]
    exact hlp

omit [Fintype PropType] in
/-- Support in the composite dominates support in `B`. -/
lemma supp_right_le {p : PropType} : supp B p ≤ supp comp.composed p := by
  dsimp [supp]
  apply iSup_le
  intro n
  have hB : OrderHom.lfp ⟨PhiPos B p, PhiPos_monotone B p⟩ n =
      ⨆ (σ : PositiveTerminatedPathsLE B p n (Fintype.card B.Node)), positivePathTrust B σ.property.left := by
    apply lfp_PhiPos_eq_supp_le_N
  rw [hB]
  apply iSup_le
  intro σ
  rcases σ with ⟨⟨t, path⟩, hσ⟩
  let path' := comp.mapPathRight path
  let σ' : PositiveTerminatedPathsLE comp.composed p (comp.node_right n) (Fintype.card comp.composed.Node) := by
    have hle : path'.1.length ≤ Fintype.card comp.composed.Node := by
      simp [path']
      have h1 : path.1.length ≤ Fintype.card B.Node := hσ.right.2
      have h2 : Fintype.card B.Node ≤ Fintype.card comp.composed.Node := by
        apply Fintype.card_le_of_injective comp.node_right comp.node_right_inj
      omega
    exact ⟨⟨comp.node_right t, path'⟩,
      ⟨comp.mapPositiveTerminatedRight hσ.left, by simp [path', mapPathRight, hσ.right.1], hle⟩⟩
  have hle : positivePathTrust comp.composed σ'.property.left = positivePathTrust B hσ.left := by
    simp [σ', path', positivePathTrust, pathTrust, mapPathRight, Function.comp_def, comp.trust_right]
  have hcomp : OrderHom.lfp ⟨PhiPos comp.composed p, PhiPos_monotone comp.composed p⟩ (comp.node_right n) =
      ⨆ (τ : PositiveTerminatedPathsLE comp.composed p (comp.node_right n) (Fintype.card comp.composed.Node)),
        positivePathTrust comp.composed τ.property.left := by
    apply lfp_PhiPos_eq_supp_le_N
  have hlfp : positivePathTrust comp.composed σ'.property.left ≤
      OrderHom.lfp ⟨PhiPos comp.composed p, PhiPos_monotone comp.composed p⟩ (comp.node_right n) := by
    rw [hcomp]
    apply le_iSup (fun τ => positivePathTrust comp.composed τ.property.left) σ'
  have hsup : OrderHom.lfp ⟨PhiPos comp.composed p, PhiPos_monotone comp.composed p⟩ (comp.node_right n) ≤
      supp comp.composed p := by
    apply le_iSup (fun n' => OrderHom.lfp ⟨PhiPos comp.composed p, PhiPos_monotone comp.composed p⟩ n') (comp.node_right n)
  rw [hle] at hlfp
  exact hlfp.trans hsup

omit [Fintype PropType] [IsNonInflationary V] in
/-- Kleene iterates of negative propagation embed from `B` into the composite. -/
lemma PhiNeg_iter_right_le (p : PropType) (k : ℕ) (n : B.Node) :
    (PhiNeg B p)^[k] ⊥ n ≤ (PhiNeg comp.composed p)^[k] ⊥ (comp.node_right n) := by
  revert n
  induction k with
  | zero =>
    intro n
    simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [PhiNeg]
    apply iSup_le
    intro e
    apply iSup_le
    intro he
    -- Embed the edge into the composite.
    let e' := comp.edge_right e
    have he' : comp.composed.contradictionRel (comp.composed.rel e') ∧ comp.composed.src e' = comp.node_right n := by
      simp [e', comp.contradictionRel_right, comp.rel_right, comp.src_right, he]
    have htrust : B.trust e = comp.composed.trust e' := by
      simp [e', comp.trust_right]
    have htgt : comp.composed.tgt e' = comp.node_right (B.tgt e) := by
      simp [e', comp.tgt_right]
    have hlabel : comp.composed.lambda (Sum.inr (Sum.inr (comp.composed.tgt e'))) = p ↔
        B.lambda (Sum.inr (Sum.inr (B.tgt e))) = p := by
      simp [e', comp.lambda_right, comp.tgt_right]
    have hle : B.trust e ⊗ (if B.lambda (Sum.inr (Sum.inr (B.tgt e))) = p then ⊤
          else (PhiNeg B p)^[k] ⊥ (B.tgt e)) ≤
        comp.composed.trust e' ⊗ (if comp.composed.lambda (Sum.inr (Sum.inr (comp.composed.tgt e'))) = p then ⊤
          else (PhiNeg comp.composed p)^[k] ⊥ (comp.composed.tgt e')) := by
      rw [htrust]
      by_cases h : B.lambda (Sum.inr (Sum.inr (B.tgt e))) = p
      · have h' : comp.composed.lambda (Sum.inr (Sum.inr (comp.composed.tgt e'))) = p := by
          rw [hlabel]
          exact h
        rw [if_pos h, if_pos h']
      · have h' : comp.composed.lambda (Sum.inr (Sum.inr (comp.composed.tgt e'))) ≠ p := by
          intro h''
          apply h
          rw [← hlabel]
          exact h''
        rw [if_neg h, if_neg h', htgt]
        exact mul_left_mono (ih (B.tgt e))
    apply le_trans hle
    apply le_iSup_of_le e'
    apply le_iSup_of_le he'
    rfl

omit [Fintype PropType] [IsNonInflationary V] in
/-- Negative support in the composite dominates negative support in `B`. -/
lemma nsupp_right_le {p : PropType} : nsupp B p ≤ nsupp comp.composed p := by
  dsimp [nsupp]
  apply iSup_le
  intro n
  have hB : OrderHom.lfp ⟨PhiNeg B p, PhiNeg_monotone B p⟩ n = ⨆ k, (PhiNeg B p)^[k] ⊥ n := by
    rw [fixedPoints.lfp_eq_sSup_iterate ⟨PhiNeg B p, PhiNeg_monotone B p⟩
      (PhiNeg_omegaScottContinuous B p)]
    simp [iSup_apply]
  rw [hB]
  apply iSup_le
  intro k
  have h1 : (PhiNeg B p)^[k] ⊥ n ≤ (PhiNeg comp.composed p)^[k] ⊥ (comp.node_right n) :=
    PhiNeg_iter_right_le comp p k n
  have h2 : (PhiNeg comp.composed p)^[k] ⊥ (comp.node_right n) ≤
      OrderHom.lfp ⟨PhiNeg comp.composed p, PhiNeg_monotone comp.composed p⟩ (comp.node_right n) := by
    rw [fixedPoints.lfp_eq_sSup_iterate ⟨PhiNeg comp.composed p, PhiNeg_monotone comp.composed p⟩
      (PhiNeg_omegaScottContinuous comp.composed p)]
    simp [iSup_apply]
    apply le_iSup _ k
  have h3 : OrderHom.lfp ⟨PhiNeg comp.composed p, PhiNeg_monotone comp.composed p⟩ (comp.node_right n) ≤
      nsupp comp.composed p := by
    apply le_iSup (fun n' => OrderHom.lfp ⟨PhiNeg comp.composed p, PhiNeg_monotone comp.composed p⟩ n')
      (comp.node_right n)
  exact h1.trans (h2.trans h3)

end OCNComposition

/-- Positive-evidence candidates for proposition `p` in `C`. -/
noncomputable def posCandidates (C : OCN V PropType Rel) (p : PropType) : Finset C.Edge :=
  Finset.univ.filter (fun e =>
    C.positiveRel (C.rel e) ∧ C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p)

/-- Negative-evidence candidates for proposition `p` in `C`. -/
noncomputable def negCandidates (C : OCN V PropType Rel) (p : PropType) : Finset C.Edge :=
  Finset.univ.filter (fun e =>
    C.contradictionRel (C.rel e) ∧ C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p)

/-- Uncertainty propagated along the best positive path for `p`: the smallest
uncertainty among all positive edges terminating at `p`. -/
noncomputable def uncprop (C : OCN V PropType Rel) (p : PropType) : SubjectiveOpinion :=
  let cands := posCandidates C p
  if h : cands.Nonempty then
    C.unc (Classical.choose (Finset.exists_min_image cands (fun e => (C.unc e).u) h))
  else
    ⟨0, 0, 1, 1/2, by linarith, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Uncertainty propagated along the best negative path for `p`. -/
noncomputable def uncpropNeg (C : OCN V PropType Rel) (p : PropType) : SubjectiveOpinion :=
  let cands := negCandidates C p
  if h : cands.Nonempty then
    C.unc (Classical.choose (Finset.exists_min_image cands (fun e => (C.unc e).u) h))
  else
    ⟨0, 0, 1, 1/2, by linarith, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Propagated Dempster--Shafer conflict

Conflict between positive and negative evidence for `p`: the smallest possible
Dempster--Shafer conflict among all candidate edge pairs.

This corresponds to the paper's unnormalised D--S conflict `c'_DS(p)`.  It is
related to, but distinct from, the algebraic conflict `supp(p) ⊗ nsupp(p)` used
in the admissibility predicate `Gen` (Definition 5.5); the two measures are
compared in `Uncertainty/DSBound.lean`. -/
noncomputable def cDSprop (C : OCN V PropType Rel) (p : PropType) : ℝ :=
  let pos := posCandidates C p
  let neg := negCandidates C p
  if hp : pos.Nonempty ∧ neg.Nonempty then
    dsConflict
      (C.unc (Classical.choose (Finset.exists_min_image (pos ×ˢ neg)
        (fun pr => dsConflict (C.unc pr.1) (C.unc pr.2)) (by simp [hp]))).1)
      (C.unc (Classical.choose (Finset.exists_min_image (pos ×ˢ neg)
        (fun pr => dsConflict (C.unc pr.1) (C.unc pr.2)) (by simp [hp]))).2)
  else
    1

/-- The paper's algebraic conflict measure `K(p) = supp(p) ⊗ nsupp(p)`.

This is the conflict measure used in the admissibility predicate `Gen`
(Definition 5.5).  Its preservation under composition is treated as an explicit
interface assumption in the admissibility theorems, matching the paper's
Corollary 5.9. -/
def algebraicConflict (C : OCN V PropType Rel) (p : PropType) : V :=
  supp C p ⊗ nsupp C p

/-- Admissible generation set with thresholds `θ`, `κ ∈ V` and `ε ∈ ℝ`.

A proposition `p` is in `Gen` when its positive support is at least `θ`, the
uncertainty of the best positive path is at most `ε`, the algebraic conflict is
at most `κ`, and positive support strictly exceeds negative support.  This is
Definition 5.5 of the paper.  The preservation of the last two conditions under
composition is treated as explicit interface assumptions in the admissibility
theorems, exactly as in Corollary 5.9. -/
def Gen (C : OCN V PropType Rel) (θ κ : V) (ε : ℝ) : Set PropType :=
  { p : PropType | supp C p ≥ θ ∧ (uncprop C p).u ≤ ε ∧ algebraicConflict C p ≤ κ ∧ supp C p > nsupp C p }

omit [Fintype PropType] in
/-- Composition lower bound: the support of `p` in the composed OCN is at least
the product of the support of `p` in `B` and the support of the interface
proposition `q` in `A`, under the interface trust condition. -/
theorem composition_lower_bound {A B : OCN V PropType Rel} {q p : PropType}
    (comp : OCNComposition A B q)
    (h_interface : supp A q ≥ ⊤) :
    supp comp.composed p ≥ supp B p ⊗ supp A q := by
  have hAq : supp A q = ⊤ := le_antisymm le_top h_interface
  rw [hAq]
  have hmul : supp B p ⊗ (⊤ : V) = supp B p := by
    rw [show (⊤ : V) = (1 : V) by rw [Quantale.one_eq_top]]
    rw [mul_one]
  rw [hmul]
  exact comp.supp_right_le

omit [IsNonInflationary V] [Fintype PropType] in
/-- Gating: if `p ∈ Gen` then it cannot be an unsupported hallucination.

Membership in `Gen` implies positive support at least `θ` and, by the paper's
Definition 5.5, also strictly dominates negative support. -/
theorem gating {C : OCN V PropType Rel} {θ κ : V} {ε : ℝ} {p : PropType}
    (hp : p ∈ Gen C θ κ ε) :
    supp C p ≥ θ ∧ supp C p > nsupp C p := by
  simp [Gen] at hp
  exact ⟨hp.1, hp.2.2.2⟩

namespace OCNComposition

variable {A B : OCN V PropType Rel} {q p : PropType} {θ κ : V} {ε : ℝ} (comp : OCNComposition A B q)

omit [IsNonInflationary V] [Fintype PropType] in
lemma posCandidates_right_subset : Finset.image comp.edge_right (posCandidates B p) ⊆ posCandidates comp.composed p := by
  intro e he
  simp at he
  rcases he with ⟨e', he', rfl⟩
  simp [posCandidates] at he' ⊢
  refine ⟨?_, ?_⟩
  · rw [comp.rel_right]
    rw [comp.positiveRel_right]
    exact he'.1
  · rw [comp.tgt_right, comp.lambda_right]
    exact he'.2

omit [IsNonInflationary V] [Fintype PropType] in
lemma negCandidates_right_subset : Finset.image comp.edge_right (negCandidates B p) ⊆ negCandidates comp.composed p := by
  intro e he
  simp at he
  rcases he with ⟨e', he', rfl⟩
  simp [negCandidates] at he' ⊢
  refine ⟨?_, ?_⟩
  · rw [comp.rel_right]
    rw [comp.contradictionRel_right]
    exact he'.1
  · rw [comp.tgt_right, comp.lambda_right]
    exact he'.2

omit [IsNonInflationary V] [Fintype PropType] in
lemma uncprop_eq_unc_of_nonempty {C : OCN V PropType Rel} {p : PropType}
    (h : (posCandidates C p).Nonempty) :
    uncprop C p = C.unc (Classical.choose (Finset.exists_min_image (posCandidates C p)
      (fun e => (C.unc e).u) h)) := by
  unfold uncprop
  rw [dif_pos h]

omit [IsNonInflationary V] [Fintype PropType] in
lemma uncprop_u_le_one (C : OCN V PropType Rel) (p : PropType) : (uncprop C p).u ≤ 1 := by
  by_cases h : (posCandidates C p).Nonempty
  · rw [uncprop_eq_unc_of_nonempty h]
    let o := C.unc (Classical.choose (Finset.exists_min_image (posCandidates C p)
      (fun e => (C.unc e).u) h))
    have h1 : o.u ≤ 1 := by
      have h2 : o.u = 1 - o.b - o.d := by linarith [o.sum_eq]
      rw [h2]
      linarith [o.nonneg_b, o.nonneg_d]
    exact h1
  · unfold uncprop
    rw [dif_neg h]

omit [IsNonInflationary V] [Fintype PropType] in
lemma uncprop_right_le (hB : (posCandidates B p).Nonempty) :
    (uncprop comp.composed p).u ≤ (uncprop B p).u := by
  let cB := posCandidates B p
  let cC := posCandidates comp.composed p
  have hC : cC.Nonempty := by
    rcases hB with ⟨e, he⟩
    use comp.edge_right e
    exact Finset.mem_of_subset (comp.posCandidates_right_subset) (Finset.mem_image_of_mem _ he)
  let eB := Classical.choose (Finset.exists_min_image cB (fun e => (B.unc e).u) hB)
  let eC := Classical.choose (Finset.exists_min_image cC (fun e => (comp.composed.unc e).u) hC)
  have hBprop := Classical.choose_spec (Finset.exists_min_image cB (fun e => (B.unc e).u) hB)
  have hCprop := Classical.choose_spec (Finset.exists_min_image cC (fun e => (comp.composed.unc e).u) hC)
  have heC' : comp.edge_right eB ∈ cC :=
    Finset.mem_of_subset comp.posCandidates_right_subset (Finset.mem_image_of_mem _ hBprop.1)
  have h1 : (comp.composed.unc eC).u ≤ (comp.composed.unc (comp.edge_right eB)).u :=
    hCprop.2 (comp.edge_right eB) heC'
  rw [comp.unc_right] at h1
  rw [show (uncprop comp.composed p).u = (comp.composed.unc eC).u by rw [uncprop_eq_unc_of_nonempty hC]]
  rw [show (uncprop B p).u = (B.unc eB).u by rw [uncprop_eq_unc_of_nonempty hB]]
  exact h1

omit [IsNonInflationary V] [Fintype PropType] in
lemma cDSprop_le_one (C : OCN V PropType Rel) (p : PropType) : cDSprop C p ≤ 1 := by
  by_cases hp : (posCandidates C p).Nonempty ∧ (negCandidates C p).Nonempty
  · unfold cDSprop
    rw [dif_pos hp]
    let pr := Classical.choose (Finset.exists_min_image (posCandidates C p ×ˢ negCandidates C p)
      (fun pr => dsConflict (C.unc pr.1) (C.unc pr.2)) (by simp [hp]))
    let o1 := C.unc pr.1
    let o2 := C.unc pr.2
    unfold dsConflict
    have h1 : o1.b ≤ 1 := by linarith [o1.sum_eq, o1.nonneg_d, o1.nonneg_u]
    have h2 : o1.d ≤ 1 := by linarith [o1.sum_eq, o1.nonneg_b, o1.nonneg_u]
    have h3 : o2.b ≤ 1 := by linarith [o2.sum_eq, o2.nonneg_d, o2.nonneg_u]
    have h4 : o2.d ≤ 1 := by linarith [o2.sum_eq, o2.nonneg_b, o2.nonneg_u]
    have h5 : o1.b * o2.d ≤ o2.d := by
      apply mul_le_of_le_one_left
      · linarith [o2.nonneg_d]
      · exact h1
    have h6 : o1.d * o2.b ≤ o2.b := by
      apply mul_le_of_le_one_left
      · linarith [o2.nonneg_b]
      · exact h2
    have h7 : o2.b + o2.d ≤ 1 := by linarith [o2.sum_eq, o2.nonneg_u]
    linarith [h5, h6, h7]
  · unfold cDSprop
    rw [dif_neg hp]

omit [IsNonInflationary V] [Fintype PropType] in
lemma cDSprop_right_le (hB : (posCandidates B p).Nonempty ∧ (negCandidates B p).Nonempty) :
    cDSprop comp.composed p ≤ cDSprop B p := by
  let posB := posCandidates B p
  let negB := negCandidates B p
  let posC := posCandidates comp.composed p
  let negC := negCandidates comp.composed p
  have hposC : posC.Nonempty := by
    rcases hB.1 with ⟨e, he⟩
    use comp.edge_right e
    exact Finset.mem_of_subset comp.posCandidates_right_subset (Finset.mem_image_of_mem _ he)
  have hnegC : negC.Nonempty := by
    rcases hB.2 with ⟨e, he⟩
    use comp.edge_right e
    exact Finset.mem_of_subset comp.negCandidates_right_subset (Finset.mem_image_of_mem _ he)
  let pairsB := posB ×ˢ negB
  let pairsC := posC ×ˢ negC
  have hpB : pairsB.Nonempty := by
    rcases hB.1 with ⟨e1, he1⟩
    rcases hB.2 with ⟨e2, he2⟩
    use (e1, e2)
    rw [Finset.mem_product]
    constructor <;> assumption
  have hpC : pairsC.Nonempty := by
    rcases hposC with ⟨e1, he1⟩
    rcases hnegC with ⟨e2, he2⟩
    use (e1, e2)
    rw [Finset.mem_product]
    constructor <;> assumption
  let prB := Classical.choose (Finset.exists_min_image pairsB
    (fun pr => dsConflict (B.unc pr.1) (B.unc pr.2)) hpB)
  let prC := Classical.choose (Finset.exists_min_image pairsC
    (fun pr => dsConflict (comp.composed.unc pr.1) (comp.composed.unc pr.2)) hpC)
  have hBprop := Classical.choose_spec (Finset.exists_min_image pairsB
    (fun pr => dsConflict (B.unc pr.1) (B.unc pr.2)) hpB)
  have hCprop := Classical.choose_spec (Finset.exists_min_image pairsC
    (fun pr => dsConflict (comp.composed.unc pr.1) (comp.composed.unc pr.2)) hpC)
  have hmemC : (comp.edge_right prB.1, comp.edge_right prB.2) ∈ pairsC := by
    rw [Finset.mem_product]
    constructor
    · exact Finset.mem_of_subset comp.posCandidates_right_subset (Finset.mem_image_of_mem _ (Finset.mem_product.1 hBprop.1).1)
    · exact Finset.mem_of_subset comp.negCandidates_right_subset (Finset.mem_image_of_mem _ (Finset.mem_product.1 hBprop.1).2)
  have h1 : dsConflict (comp.composed.unc prC.1) (comp.composed.unc prC.2) ≤
      dsConflict (comp.composed.unc (comp.edge_right prB.1)) (comp.composed.unc (comp.edge_right prB.2)) :=
    hCprop.2 _ hmemC
  rw [comp.unc_right, comp.unc_right] at h1
  rw [show cDSprop comp.composed p = dsConflict (comp.composed.unc prC.1) (comp.composed.unc prC.2) by
    unfold cDSprop; rw [dif_pos ⟨hposC, hnegC⟩]]
  rw [show cDSprop B p = dsConflict (B.unc prB.1) (B.unc prB.2) by
    unfold cDSprop; rw [dif_pos hB]]
  exact h1

end OCNComposition

omit [Fintype PropType] in
/-- Admissibility is preserved under OCN composition.

If the interface proposition `q` is fully supported in `A` and `p` is admissible
in `B`, then `p` is admissible in the composite, provided the composition does
not reverse the strict dominance of positive support over negative support and
does not increase the algebraic conflict beyond `κ`.  These two conditions are
the paper's implicit interface assumptions in Definition 5.5 and Corollary 5.9. -/
theorem admissibility {A B : OCN V PropType Rel} {q p : PropType}
    (comp : OCNComposition A B q)
    (θ κ : V) (ε : ℝ)
    (_hA : p ∈ Gen A θ κ ε)
    (hB : p ∈ Gen B θ κ ε)
    (h_interface : supp A q ≥ ⊤)
    (h_neg : supp comp.composed p > nsupp comp.composed p)
    (h_conflict : algebraicConflict comp.composed p ≤ κ) :
    p ∈ Gen comp.composed θ κ ε := by
  simp [Gen] at _hA hB ⊢
  refine ⟨?_, ?_, h_conflict, h_neg⟩
  · -- Support: `supp B p ⊗ supp A q ≤ supp (composed) p` and `supp A q = ⊤`.
    have h : supp B p ⊗ supp A q ≤ supp comp.composed p :=
      composition_lower_bound comp h_interface
    have hAq : supp A q = ⊤ := le_antisymm le_top h_interface
    have hB_supp : supp B p ⊗ supp A q ≥ θ := by
      rw [hAq]
      have hmul : supp B p ⊗ (⊤ : V) = supp B p := by
        rw [show (⊤ : V) = (1 : V) by rw [Quantale.one_eq_top]]
        rw [mul_one]
      rw [hmul]
      exact hB.1
    exact h.trans' hB_supp
  · -- Positive uncertainty: the minimum uncertainty cannot increase.
    by_cases hBpos : (posCandidates B p).Nonempty
    · exact (comp.uncprop_right_le hBpos).trans hB.2.1
    · have h1 : (uncprop B p).u = 1 := by
        unfold uncprop
        rw [dif_neg hBpos]
      have h2 : (uncprop comp.composed p).u ≤ 1 := OCNComposition.uncprop_u_le_one comp.composed p
      linarith [h2, hB.2.1, h1]

omit [Fintype PropType] in
/-- Admissibility is preserved under composition for the Boolean instantiation.

This is a thin wrapper around `admissibility`; the Boolean projection parameters
are part of the statement but are not used in the composition argument.  The
strict `supp > nsupp` and bounded-conflict conditions are exposed as explicit
hypotheses, matching the paper's interface assumptions in Corollary 5.9. -/
theorem admissibility_boolean {A B : OCN V PropType Rel} {q p : PropType}
    (comp : OCNComposition A B q)
    (θ_conv ε_conv : ℝ) [BooleanProjectionParams θ_conv ε_conv]
    (θ κ : V) (ε : ℝ)
    (_hA : p ∈ Gen A θ κ ε)
    (hB : p ∈ Gen B θ κ ε)
    (h_interface : supp A q ≥ ⊤)
    (h_neg : supp comp.composed p > nsupp comp.composed p)
    (h_conflict : algebraicConflict comp.composed p ≤ κ) :
    p ∈ Gen comp.composed θ κ ε :=
  admissibility comp θ κ ε _hA hB h_interface h_neg h_conflict

omit [Fintype PropType] in
/-- Admissibility is preserved under composition for the Gödel instantiation. -/
theorem admissibility_godel {A B : OCN V PropType Rel} {q p : PropType}
    (comp : OCNComposition A B q)
    (θ κ : V) (ε : ℝ)
    (_hA : p ∈ Gen A θ κ ε)
    (hB : p ∈ Gen B θ κ ε)
    (h_interface : supp A q ≥ ⊤)
    (h_neg : supp comp.composed p > nsupp comp.composed p)
    (h_conflict : algebraicConflict comp.composed p ≤ κ) :
    p ∈ Gen comp.composed θ κ ε :=
  admissibility comp θ κ ε _hA hB h_interface h_neg h_conflict

end OCNLean
