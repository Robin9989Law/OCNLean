/-
# Trust Propagation in OCNs

This file defines the backward propagation operators `PhiPos` and `PhiNeg` for
trust support and refutation, proves their monotonicity, and states the finite
Kleene-iteration characterization of support used in the paper.

The file proves the Kleene/path correspondence and the loop-elimination
bound for non-inflationary quantales, so the finite convergence result is fully
formalized.
-/

import OCNLean.OCN.Basic
import OCNLean.Quantale.Instances
import Mathlib.Order.FixedPoints
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Duplicate
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Order.OmegaCompletePartialOrder

namespace OCNLean

open Function OmegaCompletePartialOrder ωScottContinuous

universe u v w

variable {Rel : Type u} {V : Type v} [Quantale V] {PropType : Type w}
  [DecidableEq PropType] (C : OCN V PropType Rel)

section Propagation

/-- Backward positive-support propagation for target proposition `p`.

`PhiPos p x n` collects, for every positive edge `e` leaving `n`, the trust of
`e` multiplied by either `⊤` (if the target node is labelled `p`) or the
previously computed value `x (tgt e)`. -/
def PhiPos (p : PropType) (x : C.Node → V) (n : C.Node) : V :=
  ⨆ (e : C.Edge) (_ : C.positiveRel (C.rel e) ∧ C.src e = n),
    C.trust e ⊗ (if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤ else x (C.tgt e))

/-- Backward contradiction propagation for target proposition `p`.

Defined analogously to `PhiPos` using `contradictionRel` instead of
`positiveRel`. -/
def PhiNeg (p : PropType) (x : C.Node → V) (n : C.Node) : V :=
  ⨆ (e : C.Edge) (_ : C.contradictionRel (C.rel e) ∧ C.src e = n),
    C.trust e ⊗ (if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤ else x (C.tgt e))

variable (p : PropType)

/-- `PhiPos p` is monotone. -/
lemma PhiPos_monotone : Monotone (PhiPos C p) := by
  intro x y h n
  simp only [PhiPos]
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  split_ifs with hlp
  · apply le_iSup_of_le e
    apply le_iSup_of_le he
    simp [hlp]
  · have hxy : C.trust e ⊗ x (C.tgt e) ≤ C.trust e ⊗ y (C.tgt e) :=
      mul_left_mono (h (C.tgt e))
    apply le_trans hxy
    apply le_iSup_of_le e
    apply le_iSup_of_le he
    simp [hlp]

/-- `PhiNeg p` is monotone. -/
lemma PhiNeg_monotone : Monotone (PhiNeg C p) := by
  intro x y h n
  simp only [PhiNeg]
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  split_ifs with hlp
  · apply le_iSup_of_le e
    apply le_iSup_of_le he
    simp [hlp]
  · have hxy : C.trust e ⊗ x (C.tgt e) ≤ C.trust e ⊗ y (C.tgt e) :=
      mul_left_mono (h (C.tgt e))
    apply le_trans hxy
    apply le_iSup_of_le e
    apply le_iSup_of_le he
    simp [hlp]

end Propagation

section Kleene

open Function

/-- A positive-terminated path for `p` is a path of positive edges whose last
node is labelled `p`. -/
def IsPositiveTerminatedPath (p : PropType) {s t : C.Node} (path : Path C s t) : Prop :=
  path.1.Chain' (fun e e' => C.tgt e = C.src e') ∧
  (∀ e ∈ path.1, C.positiveRel (C.rel e)) ∧
  C.lambda (Sum.inr (Sum.inr t)) = p

/-- Trust of a positive-terminated path is just the product of edge trusts. -/
def positivePathTrust {p : PropType} {s t : C.Node} {path : Path C s t}
    (_ : IsPositiveTerminatedPath C p path) : V :=
  pathTrust C path

/-- The set of positive-terminated paths from `n` to `p` with at most `k` edges.
Since `Node` and `Edge` are finite this set is finite. -/
def PositiveTerminatedPathsLE (p : PropType) (n : C.Node) (k : ℕ) : Set (Σ t : C.Node, Path C n t) :=
  { σ | IsPositiveTerminatedPath C p σ.2 ∧ σ.2.1 ≠ [] ∧ σ.2.1.length ≤ k }

/-- Prepend an edge `e` to a path, provided `e` ends where the path begins. -/
def Path.cons (e : C.Edge) {s t : C.Node} (path : Path C s t) (h : C.tgt e = s) :
    Path C (C.src e) t :=
  ⟨e :: path.1, by
    rcases path with ⟨es, hp⟩
    rcases hp with ⟨rfl, hst⟩ | ⟨hc, hh, hl⟩
    · simp [hst, h]
    · have hne : es ≠ [] := by
        intro he
        simp [he, List.head?] at hh
      cases es with
      | nil =>
        contradiction
      | cons e' es' =>
        simp only [List.head?_cons, List.getLast?_cons_cons, Option.map_some]
        have hs : C.src e' = s := by simpa using hh
        right
        refine ⟨?_, trivial, hl⟩
        rw [List.chain'_cons]
        constructor
        · rw [h, hs]
        · exact hc⟩

omit [DecidableEq PropType] in
@[simp]
lemma pathTrust_cons (e : C.Edge) {s t : C.Node} (path : Path C s t) (h : C.tgt e = s) :
    pathTrust C (Path.cons C e path h) = C.trust e ⊗ pathTrust C path := by
  rcases path with ⟨es, _⟩
  simp [pathTrust, Path.cons]

omit [DecidableEq PropType] in
@[simp]
lemma Path.length_cons (e : C.Edge) {s t : C.Node} (path : Path C s t) (h : C.tgt e = s) :
    (Path.cons C e path h).1.length = path.1.length + 1 := by
  rcases path with ⟨es, _⟩
  simp [Path.cons]

omit [DecidableEq PropType] in
lemma IsPositiveTerminatedPath.cons {p : PropType} {s t : C.Node} {path : Path C s t}
    (ht : IsPositiveTerminatedPath C p path) (e : C.Edge) (h : C.tgt e = s)
    (he : C.positiveRel (C.rel e)) :
    IsPositiveTerminatedPath C p (Path.cons C e path h) := by
  rcases ht with ⟨hchain, hpos, hlp⟩
  refine ⟨?_, ?_, hlp⟩
  · have hp2 := (Path.cons C e path h).property
    rcases hp2 with ⟨heq, _⟩ | ⟨hc2, _, _⟩
    · exfalso
      exact List.cons_ne_nil e path.1 heq
    · exact hc2
  · intro e' he'
    cases he' with
    | head => exact he
    | tail _ he' => exact hpos e' he'

/-- A path consisting of a single edge. -/
def Path.single (e : C.Edge) : Path C (C.src e) (C.tgt e) :=
  ⟨[e], Or.inr ⟨List.chain'_singleton e, by simp, by simp⟩⟩

omit [DecidableEq PropType] in
@[simp]
lemma pathTrust_single (e : C.Edge) : pathTrust C (Path.single C e) = C.trust e := by
  simp [pathTrust, Path.single]

omit [DecidableEq PropType] in
@[simp]
lemma Path.length_single (e : C.Edge) : (Path.single C e).1.length = 1 := by
  simp [Path.single]

omit [DecidableEq PropType] in
lemma IsPositiveTerminatedPath.single {p : PropType} (e : C.Edge)
    (he : C.positiveRel (C.rel e))
    (hlp : C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p) :
    IsPositiveTerminatedPath C p (Path.single C e) := by
  refine ⟨?_, ?_, hlp⟩
  · simp [Path.single]
  · intro e' he'
    simp [Path.single, List.mem_singleton] at he' ⊢
    rwa [he']

/-- Non-empty path decomposed into its first edge and the remaining path. -/
def Path.tail {s t : C.Node} (path : Path C s t) (hne : path.1 ≠ []) :
    Σ e : C.Edge, Path C (C.tgt e) t :=
  let e := path.1.head hne
  let es' := path.1.tail
  ⟨e, ⟨es', by
    rcases path with ⟨es, hp⟩
    have he : e = es.head hne := by simp [e]
    have hes : es' = es.tail := by simp [es']
    rw [he, hes]
    rcases hp with ⟨rfl, rfl⟩ | ⟨hc, hh, hl⟩
    · contradiction
    · cases es with
      | nil => contradiction
      | cons e0 es0 =>
        simp only [List.head_cons, List.tail_cons]
        cases es0 with
        | nil =>
          left
          constructor
          · rfl
          · simpa using hl
        | cons e1 es1 =>
          rw [List.chain'_cons] at hc
          right
          refine ⟨hc.2, ?_, hl⟩
          · simp
            exact hc.1.symm⟩⟩

omit [DecidableEq PropType] in
@[simp]
lemma Path.tail_fst {s t : C.Node} (path : Path C s t) (hne : path.1 ≠ []) :
    (Path.tail C path hne).1 = path.1.head hne := rfl

omit [DecidableEq PropType] in
@[simp]
lemma Path.tail_snd_val {s t : C.Node} (path : Path C s t) (hne : path.1 ≠ []) :
    (Path.tail C path hne).2.1 = path.1.tail := rfl

omit [DecidableEq PropType] in
lemma Path.head_src {s t : C.Node} (path : Path C s t) (hne : path.1 ≠ []) :
    C.src (path.1.head hne) = s := by
  have h_head : path.1.head? = some (path.1.head hne) := by
    rw [List.head?_eq_head hne]
  have h_src : Option.map C.src path.1.head? = some s := by
    rcases path with ⟨es, hp⟩
    cases hp with
    | inl h => simp [h] at hne
    | inr h => exact h.2.1
  rw [h_head] at h_src
  simp at h_src
  exact h_src

omit [DecidableEq PropType] in
lemma Path.head_mem {s t : C.Node} (path : Path C s t) (hne : path.1 ≠ []) :
    path.1.head hne ∈ path.1 := by
  apply List.head_mem

omit [DecidableEq PropType] in
lemma pathTrust_tail {s t : C.Node} (path : Path C s t) (hne : path.1 ≠ []) :
    pathTrust C path =
    C.trust (Path.tail C path hne).1 ⊗ pathTrust C (Path.tail C path hne).2 := by
  let l := path.1.map C.trust
  have hne' : l ≠ [] := by
    intro h
    apply hne
    simpa [l] using h
  have hprod : l.prod = l.head hne' * l.tail.prod := by
    generalize hl : l = l0 at hne' ⊢
    cases l0 with
    | nil => contradiction
    | cons a l' =>
      simp [List.prod_cons]
  have hhead : l.head hne' = C.trust (path.1.head hne) := by
    rw [List.head_map]
  have htail : l.tail.prod = (path.1.tail.map C.trust).prod := by
    rw [List.map_tail]
  calc
    pathTrust C path = l.prod := by simp [pathTrust, l]
    _ = C.trust (path.1.head hne) * (path.1.tail.map C.trust).prod := by
        rw [hprod, hhead, htail]
    _ = C.trust (Path.tail C path hne).1 ⊗ pathTrust C (Path.tail C path hne).2 := by
        simp [Path.tail_fst, Path.tail_snd_val, pathTrust]

omit [DecidableEq PropType] in
lemma Path.length_tail {s t : C.Node} (path : Path C s t) (hne : path.1 ≠ []) :
    (Path.tail C path hne).2.1.length = path.1.length - 1 := by
  simp [Path.tail_fst, Path.tail_snd_val, List.length_tail]

omit [DecidableEq PropType] in
lemma IsPositiveTerminatedPath.tail {p : PropType} {s t : C.Node} {path : Path C s t}
    (ht : IsPositiveTerminatedPath C p path) (hne : path.1 ≠ []) :
    IsPositiveTerminatedPath C p (Path.tail C path hne).2 := by
  rcases ht with ⟨hchain, hpos, hlp⟩
  rcases path with ⟨es, hp⟩
  cases es with
  | nil => contradiction
  | cons e es' =>
    refine ⟨?_, ?_, hlp⟩
    · cases es' with
      | nil => simp
      | cons e' es'' =>
        simp at hchain
        exact hchain.2
    · intro e' he'
      apply hpos e'
      exact List.mem_cons_of_mem _ he'

/-- Transport a positive-terminated path set element along an equality of source
nodes. -/
def PositiveTerminatedPathsLE.castSource {C : OCN V PropType Rel} {p : PropType}
    {k : ℕ} {s t : C.Node} (h : s = t) :
    PositiveTerminatedPathsLE C p s k → PositiveTerminatedPathsLE C p t k
| ⟨⟨x, path⟩, hp⟩ =>
  ⟨⟨x, h ▸ path⟩, by
    rcases hp with ⟨hpos, hne, hlen⟩
    subst h
    exact ⟨hpos, hne, hlen⟩⟩

omit [DecidableEq PropType] in
lemma pathTrust_castSource {C : OCN V PropType Rel} {s t x : C.Node} (h : s = t)
    (path : Path C s x) :
    pathTrust C (h ▸ path) = pathTrust C path := by
  subst h
  rfl

omit [DecidableEq PropType] in
lemma positivePathTrust_castSource {C : OCN V PropType Rel} {p : PropType}
    {s t : C.Node} {k : ℕ} (h : s = t)
    (σ : PositiveTerminatedPathsLE C p s k) :
    positivePathTrust C (PositiveTerminatedPathsLE.castSource h σ).property.left
      = positivePathTrust C σ.property.left := by
  rcases σ with ⟨⟨_x, path⟩, hp⟩
  simp [PositiveTerminatedPathsLE.castSource, positivePathTrust, pathTrust_castSource h path]

omit [DecidableEq PropType] in
@[simp]
lemma PositiveTerminatedPathsLE.castSource_val_snd {C : OCN V PropType Rel} {p : PropType}
    {s t : C.Node} {k : ℕ} (h : s = t) (σ : PositiveTerminatedPathsLE C p s k) :
    (PositiveTerminatedPathsLE.castSource h σ).val.2 = h ▸ σ.val.2 := by
  rcases σ with ⟨⟨_x, path⟩, hp⟩
  simp [PositiveTerminatedPathsLE.castSource]

/-- Embed a single positive edge whose target is labelled `p` into the set of
positive-terminated paths of length at most `k+1`. -/
def PositiveTerminatedPathsLE.single {p : PropType} (e : C.Edge)
    (he : C.positiveRel (C.rel e))
    (hlp : C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p) (k : ℕ) :
    PositiveTerminatedPathsLE C p (C.src e) (k + 1) :=
  ⟨⟨C.tgt e, Path.single C e⟩, by
    constructor
    · exact IsPositiveTerminatedPath.single C e he hlp
    · constructor
      · simp [Path.single]
      · simp [Path.length_single]⟩

/-- Prepend a positive edge `e` to a positive-terminated path of length at most
`k`, yielding a path of length at most `k+1`. -/
def PositiveTerminatedPathsLE.prepend {p : PropType} {k : ℕ}
    (e : C.Edge) (he : C.positiveRel (C.rel e))
    (σ : PositiveTerminatedPathsLE C p (C.tgt e) k) :
    PositiveTerminatedPathsLE C p (C.src e) (k + 1) :=
  ⟨⟨σ.val.1, Path.cons C e σ.val.2 rfl⟩, by
    constructor
    · apply IsPositiveTerminatedPath.cons C σ.property.left e rfl he
    · constructor
      · simp [Path.cons]
      · simp [Path.length_cons]
        linarith [σ.property.2.2]⟩

/-- Kleene iteration of `PhiPos p` starting from `⊥` equals the join over
positive-terminated paths with at most `k` edges.

This is the key approximation lemma underlying the fixed-point computation of
support. -/
theorem PhiPos_iter_eq_paths (p : PropType) (k : ℕ) (n : C.Node) :
    (PhiPos C p)^[k] ⊥ n =
    ⨆ (σ : PositiveTerminatedPathsLE C p n k), positivePathTrust C σ.property.left := by
  induction k generalizing n with
  | zero =>
    simp [Function.iterate_zero]
    have h_empty : IsEmpty (PositiveTerminatedPathsLE C p n 0) := by
      refine ⟨fun σ => ?_⟩
      rcases σ with ⟨⟨t, path⟩, h⟩
      have hne : path.1 ≠ [] := h.2.1
      have hlen : path.1.length ≤ 0 := h.2.2
      have : path.1 = [] := by
        simpa using hlen
      contradiction
    exact (iSup_of_empty (fun (σ : PositiveTerminatedPathsLE C p n 0) =>
      positivePathTrust C σ.property.left)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply' (PhiPos C p) k ⊥]
    simp only [PhiPos]
    apply le_antisymm
    · -- Forward: every edge contribution is bounded by a path of length at most
      -- `k+1`.
      apply iSup_le
      intro e
      apply iSup_le
      intro he
      split_ifs with hlp
      · -- The edge itself reaches a node labelled `p`.
        apply le_iSup_of_le
          (PositiveTerminatedPathsLE.castSource he.2
            (PositiveTerminatedPathsLE.single C e he.1 hlp k))
        simp [positivePathTrust, PositiveTerminatedPathsLE.single,
          PositiveTerminatedPathsLE.prepend, positivePathTrust_castSource,
          PositiveTerminatedPathsLE.castSource_val_snd, pathTrust_castSource,
          pathTrust_single, pathTrust_cons, ← Quantale.one_eq_top]
      · -- Prepend the edge to any path counted by the induction hypothesis.
        rw [ih (C.tgt e)]
        have : C.trust e ⊗ (⨆ (σ : PositiveTerminatedPathsLE C p (C.tgt e) k),
              positivePathTrust C σ.property.left) =
            ⨆ (σ : PositiveTerminatedPathsLE C p (C.tgt e) k),
              C.trust e ⊗ positivePathTrust C σ.property.left := by
          rw [left_distrib_iSup]
        rw [this]
        apply iSup_le
        intro σ
        apply le_iSup_of_le
          (PositiveTerminatedPathsLE.castSource he.2
            (PositiveTerminatedPathsLE.prepend C e he.1 σ))
        simp [positivePathTrust, PositiveTerminatedPathsLE.single,
          PositiveTerminatedPathsLE.prepend, positivePathTrust_castSource,
          PositiveTerminatedPathsLE.castSource_val_snd, pathTrust_castSource,
          pathTrust_single, pathTrust_cons]
    · -- Backward: every path of length at most `k+1` is bounded by the
      -- unfolding of `PhiPos`.
      apply iSup_le
      intro σ
      rcases σ with ⟨⟨t, path⟩, hσ⟩
      rcases hσ with ⟨hσ_pos, hne, hlen⟩
      rcases hσ_pos with ⟨hchain, hpos, hlp⟩
      have hne' : path.1 ≠ [] := hne
      have hlen' : path.1.length ≤ k + 1 := hlen
      have he_pos : C.positiveRel (C.rel (path.1.head hne')) :=
        hpos (path.1.head hne') (List.head_mem _)
      have hs : C.src (path.1.head hne') = n := Path.head_src C path hne'
      set e := path.1.head hne' with he
      by_cases hlen1 : path.1.length = 1
      · -- The path is a single positive edge ending at `p`.
        rcases path with ⟨es, hp⟩
        have hes : es = [e] := by
          rcases es with _ | _ <;> simp at hlen1 ⊢; tauto
        have ht : C.tgt e = t := by
          cases hp with
          | inl h => simp [h] at hne'
          | inr h =>
            rw [hes] at h
            simp at h
            tauto
        have hpt : positivePathTrust C ⟨hchain, hpos, hlp⟩ = C.trust e := by
          simp [positivePathTrust, pathTrust, hes]
        rw [hpt]
        apply le_iSup_of_le e
        apply le_iSup_of_le ⟨he_pos, hs⟩
        have hcond : C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p := by rwa [ht]
        simp [hcond, ← Quantale.one_eq_top]
      · -- The path has a first edge `e` and a non-empty tail.
        have hlen_pos : path.1.length ≥ 1 := List.length_pos_of_ne_nil hne'
        have hlen2 : path.1.length ≥ 2 := by omega
        set tail := (Path.tail C path hne').2 with htail
        have htail_len_eq : tail.1.length = path.1.length - 1 := by
          rw [htail]
          simp [Path.length_tail, hne']
        have htail_ne : tail.1 ≠ [] := by
          apply List.ne_nil_of_length_pos
          rw [htail_len_eq]
          exact Nat.sub_le_sub_right hlen2 1
        have htail_pos : IsPositiveTerminatedPath C p tail :=
          IsPositiveTerminatedPath.tail C ⟨hchain, hpos, hlp⟩ hne'
        have htail_len : tail.1.length ≤ k := by
          rw [htail_len_eq]
          exact Nat.sub_le_sub_right hlen' 1
        let σ2 : PositiveTerminatedPathsLE C p (C.tgt e) k :=
          ⟨⟨t, tail⟩, ⟨htail_pos, htail_ne, htail_len⟩⟩
        have hprod : positivePathTrust C ⟨hchain, hpos, hlp⟩ =
            C.trust e ⊗ positivePathTrust C σ2.property.left := by
          have h1 : positivePathTrust C ⟨hchain, hpos, hlp⟩ = pathTrust C path :=
            by simp [positivePathTrust]
          have h2 : positivePathTrust C σ2.property.left = pathTrust C tail :=
            by simp [positivePathTrust, σ2]
          rw [h1, h2]
          rw [pathTrust_tail C path hne']
          simp [Path.tail_fst, e, htail]
        have hle : positivePathTrust C σ2.property.left ≤ (PhiPos C p)^[k] ⊥ (C.tgt e) := by
          rw [ih (C.tgt e)]
          exact le_iSup (fun σ => positivePathTrust C σ.property.left) σ2
        have hle2 : C.trust e ⊗ positivePathTrust C σ2.property.left ≤
            C.trust e ⊗ (if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤
              else (PhiPos C p)^[k] ⊥ (C.tgt e)) := by
          split_ifs with hlp'
          · have : positivePathTrust C σ2.property.left ≤ ⊤ := le_top
            exact mul_left_mono this
          · exact mul_left_mono hle
        rw [hprod]
        exact le_trans hle2 (le_iSup_of_le e (le_iSup_of_le ⟨he_pos, hs⟩ (le_refl _)))

end Kleene

lemma PhiPos_omegaScottContinuous (p : PropType) : ωScottContinuous (PhiPos C p) := by
  apply OmegaCompletePartialOrder.ωScottContinuous.of_apply₂
  intro n
  simp only [PhiPos]
  have h1 : (fun (x : C.Node → V) => ⨆ (e : C.Edge) (he : C.positiveRel (C.rel e) ∧ C.src e = n),
        C.trust e ⊗ if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤ else x (C.tgt e)) =
      ⨆ (e : C.Edge), fun (x : C.Node → V) => ⨆ (he : C.positiveRel (C.rel e) ∧ C.src e = n),
        C.trust e ⊗ if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤ else x (C.tgt e) := by
    funext x
    simp [iSup_apply]
  rw [h1]
  apply CompleteLattice.ωScottContinuous.iSup
  intro e
  have h2 : (fun (x : C.Node → V) => ⨆ (he : C.positiveRel (C.rel e) ∧ C.src e = n),
        C.trust e ⊗ if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤ else x (C.tgt e)) =
      ⨆ (he : C.positiveRel (C.rel e) ∧ C.src e = n), fun (x : C.Node → V) =>
        C.trust e ⊗ if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤ else x (C.tgt e) := by
    funext x
    simp [iSup_apply]
  rw [h2]
  apply CompleteLattice.ωScottContinuous.iSup
  intro he
  split_ifs with hlp
  · -- Constant contribution when the target is already labelled `p`.
    have hconst : (fun (x : C.Node → V) => C.trust e ⊗ ⊤) = Function.const (C.Node → V) (C.trust e) := by
      funext x
      rw [← Quantale.one_eq_top]
      rw [Quantale.mul_one]
      rfl
    rw [hconst]
    exact OmegaCompletePartialOrder.ωScottContinuous.const
  · -- Contribution `trust e ⊗ x (tgt e)`.
    have hcomp : (fun (x : C.Node → V) => C.trust e ⊗ x (C.tgt e)) =
        (fun y => C.trust e ⊗ y) ∘ (fun x => x (C.tgt e)) := by
      funext x
      rfl
    rw [hcomp]
    apply OmegaCompletePartialOrder.ωScottContinuous.comp
    · -- Left multiplication by `trust e` preserves arbitrary joins.
      apply OmegaCompletePartialOrder.ωScottContinuous.of_monotone_map_ωSup
      refine ⟨fun x y h => mul_left_mono h, ?_⟩
      intro c
      apply eq_of_forall_ge_iff
      intro b
      have h1 : ωSup c = ⨆ i, c i := by rfl
      rw [h1]
      rw [left_distrib_iSup]
      simp [ωSup_le_iff, OmegaCompletePartialOrder.Chain.map_coe]
    · -- Evaluation at `tgt e` preserves arbitrary joins.
      exact OmegaCompletePartialOrder.ωScottContinuous.apply₂
        OmegaCompletePartialOrder.ωScottContinuous.id (C.tgt e)

lemma PhiNeg_omegaScottContinuous (p : PropType) : ωScottContinuous (PhiNeg C p) := by
  apply OmegaCompletePartialOrder.ωScottContinuous.of_apply₂
  intro n
  simp only [PhiNeg]
  have h1 : (fun (x : C.Node → V) => ⨆ (e : C.Edge) (he : C.contradictionRel (C.rel e) ∧ C.src e = n),
        C.trust e ⊗ if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤ else x (C.tgt e)) =
      ⨆ (e : C.Edge), fun (x : C.Node → V) => ⨆ (he : C.contradictionRel (C.rel e) ∧ C.src e = n),
        C.trust e ⊗ if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤ else x (C.tgt e) := by
    funext x
    simp [iSup_apply]
  rw [h1]
  apply CompleteLattice.ωScottContinuous.iSup
  intro e
  have h2 : (fun (x : C.Node → V) => ⨆ (he : C.contradictionRel (C.rel e) ∧ C.src e = n),
        C.trust e ⊗ if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤ else x (C.tgt e)) =
      ⨆ (he : C.contradictionRel (C.rel e) ∧ C.src e = n), fun (x : C.Node → V) =>
        C.trust e ⊗ if C.lambda (Sum.inr (Sum.inr (C.tgt e))) = p then ⊤ else x (C.tgt e) := by
    funext x
    simp [iSup_apply]
  rw [h2]
  apply CompleteLattice.ωScottContinuous.iSup
  intro he
  split_ifs with hlp
  · -- Constant contribution when the target is already labelled `p`.
    have hconst : (fun (x : C.Node → V) => C.trust e ⊗ ⊤) = Function.const (C.Node → V) (C.trust e) := by
      funext x
      rw [← Quantale.one_eq_top]
      rw [Quantale.mul_one]
      rfl
    rw [hconst]
    exact OmegaCompletePartialOrder.ωScottContinuous.const
  · -- Contribution `trust e ⊗ x (tgt e)`.
    have hcomp : (fun (x : C.Node → V) => C.trust e ⊗ x (C.tgt e)) =
        (fun y => C.trust e ⊗ y) ∘ (fun x => x (C.tgt e)) := by
      funext x
      rfl
    rw [hcomp]
    apply OmegaCompletePartialOrder.ωScottContinuous.comp
    · -- Left multiplication by `trust e` preserves arbitrary joins.
      apply OmegaCompletePartialOrder.ωScottContinuous.of_monotone_map_ωSup
      refine ⟨fun x y h => mul_left_mono h, ?_⟩
      intro c
      apply eq_of_forall_ge_iff
      intro b
      have h1 : ωSup c = ⨆ i, c i := by rfl
      rw [h1]
      rw [left_distrib_iSup]
      simp [ωSup_le_iff, OmegaCompletePartialOrder.Chain.map_coe]
    · -- Evaluation at `tgt e` preserves arbitrary joins.
      exact OmegaCompletePartialOrder.ωScottContinuous.apply₂
        OmegaCompletePartialOrder.ωScottContinuous.id (C.tgt e)

section Stabilization

variable [IsNonInflationary V]

omit [DecidableEq PropType] [IsNonInflationary V] in
/-- Under a non-inflationary quantale, appending an edge to a path cannot
increase its trust. -/
lemma pathTrust_append_nonincreasing {m t : C.Node}
    (e : C.Edge) (path : Path C m t) :
    pathTrust C path ⊗ C.trust e ≤ pathTrust C path := by
  have h : C.trust e ≤ (⊤ : V) := le_top
  rw [← Quantale.one_eq_top] at h
  have h' : pathTrust C path ⊗ C.trust e ≤ pathTrust C path ⊗ (𝟙 : V) :=
    mul_left_mono h
  rw [mul_one] at h'
  exact h'

omit [DecidableEq PropType] in
/-- The trust of any list of edges is bounded by the multiplicative unit. In our
quantales `𝟙 = ⊤`, so every edge trust is at most `𝟙` and the product of any
list of edges cannot exceed `𝟙`. -/
lemma listTrust_le_one (es : List C.Edge) :
    (es.map C.trust).prod ≤ (𝟙 : V) := by
  induction es with
  | nil => simp
  | cons e es' ih =>
    calc
      (C.trust e :: es'.map C.trust).prod
          = C.trust e ⊗ (es'.map C.trust).prod := by simp [List.prod_cons]
      _ ≤ C.trust e ⊗ (𝟙 : V) := mul_left_mono ih
      _ = C.trust e := by rw [mul_one]
      _ ≤ (𝟙 : V) := by
        have h' : C.trust e ⊗ (𝟙 : V) ≤ (𝟙 : V) := by
          apply nonInflationary (a := C.trust e) (b := (𝟙 : V))
          exact le_top
        rw [mul_one] at h'
        exact h'

omit [DecidableEq PropType] in
/-- The trust of any path is bounded by the multiplicative unit. -/
lemma pathTrust_le_one {s t : C.Node} (path : Path C s t) :
    pathTrust C path ≤ (𝟙 : V) := by
  rcases path with ⟨es, hp⟩
  simp [pathTrust]
  exact listTrust_le_one C es

/-- List of nodes visited by a path, including both endpoints. -/
def pathNodes {s t : C.Node} (path : Path C s t) : List C.Node :=
  s :: path.1.map C.tgt

omit [DecidableEq PropType] [IsNonInflationary V] in
lemma pathNodes_length {s t : C.Node} (path : Path C s t) :
    (pathNodes C path).length = path.1.length + 1 := by
  simp [pathNodes]

omit [DecidableEq PropType] [IsNonInflationary V] in
lemma pathNodes_get_succ_eq_tgt {s t : C.Node} (path : Path C s t) (i : ℕ)
    (hi : i < path.1.length) :
    (pathNodes C path).get ⟨i + 1, show i + 1 < (pathNodes C path).length by
      rw [pathNodes_length C path]; omega⟩ = C.tgt (path.1[i]'hi) := by
  rw [List.get_eq_getElem]
  simp [pathNodes]

omit [DecidableEq PropType] [IsNonInflationary V] in
lemma pathNodes_get_eq_src {s t : C.Node} (path : Path C s t) (i : ℕ)
    (hi : i < (pathNodes C path).length) (hi' : i < path.1.length) :
    C.src (path.1[i]'hi') = (pathNodes C path).get ⟨i, hi⟩ := by
  rw [List.get_eq_getElem]
  rcases path.property with ⟨hp, _⟩ | ⟨hc, hh, _⟩
  · -- Empty path contradicts `hi'`.
    exfalso
    simp [hp] at hi'
  · by_cases hi0 : i = 0
    · simp [hi0, pathNodes]
      have hne : path.1 ≠ [] := by
        by_contra h
        simp [h] at hi'
      have h_head : path.1.head? = some (path.1[0]) := by
        rw [List.head?_eq_head hne]
        simp [List.head_eq_getElem]
      have h_map : path.1.head?.map C.src = some (C.src (path.1[0])) := by
        rw [h_head]
        rfl
      rw [h_map] at hh
      simpa using hh
    · -- `i > 0`: use the chain property.
      have hne : path.1 ≠ [] := by
        by_contra h
        simp [h] at hi'
      have h_nodes := pathNodes_get_succ_eq_tgt C path (i - 1) (by omega)
      have h_chain := List.chain'_iff_get.mp hc (i - 1) (by omega)
      rw [List.get_eq_getElem] at h_nodes h_chain
      simp [show (i - 1 + 1 : ℕ) = i by omega] at h_nodes h_chain ⊢
      rw [h_nodes]
      exact h_chain.symm

omit [DecidableEq PropType] [IsNonInflationary V] in
lemma pathNodes_get_last {s t : C.Node} (path : Path C s t) (hne : path.1 ≠ []) :
    (pathNodes C path).get ⟨path.1.length, show path.1.length < (pathNodes C path).length by
      rw [pathNodes_length C path]; omega⟩ = t := by
  rw [List.get_eq_getElem]
  rcases path.property with ⟨hp, _⟩ | ⟨hc, hh, hl⟩
  · -- Empty path contradicts `hne`.
    exfalso
    exact hne hp
  · have hlen_pos : 0 < path.1.length := List.length_pos_of_ne_nil hne
    have hlast : path.1.getLast? = some (path.1[path.1.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getLast hne]
      simp [List.getLast_eq_getElem]
    have h_tgt : C.tgt (path.1[path.1.length - 1]'(by omega)) = t := by
      have h : Option.map C.tgt path.1.getLast? = some t := hl
      rw [hlast] at h
      simpa using h
    have h_nodes : (pathNodes C path)[path.1.length]'(by rw [pathNodes_length C path]; omega) =
        C.tgt (path.1[path.1.length - 1]'(by omega)) := by
      have h := pathNodes_get_succ_eq_tgt C path (path.1.length - 1) (by omega)
      simp [show (path.1.length - 1 + 1 : ℕ) = path.1.length by omega] at h ⊢
      exact h
    rw [h_nodes]
    exact h_tgt

omit [DecidableEq PropType] [IsNonInflationary V] in
/-- A path longer than `|Node|` repeats a node.  This formulation chooses the
repeat inside the strict prefix of nodes so that removing the loop leaves a
non-empty path. -/
lemma path_exists_duplicate_nodes {s t : C.Node} (path : Path C s t)
    (hlen : path.1.length > Fintype.card C.Node) :
    ∃ (i j : Fin (pathNodes C path).length), i < j ∧ j < path.1.length ∧
      (pathNodes C path).get i = (pathNodes C path).get j := by
  set ns := (pathNodes C path).take path.1.length with hns
  have hns_len : ns.length = path.1.length := by
    rw [hns]
    simp [pathNodes_length C path]
  have hmap_len : (path.1.map C.tgt).length = path.1.length := by simp
  have hns_nodup : ¬ns.Nodup := by
    by_contra h
    have : ns.length ≤ Fintype.card C.Node := List.Nodup.length_le_card h
    omega
  rw [List.nodup_iff_injective_get] at hns_nodup
  simp only [Function.Injective, not_forall, Classical.not_imp, not_not] at hns_nodup
  rcases hns_nodup with ⟨i, j, hneq, heq⟩
  have hlen_nodes : (pathNodes C path).length = path.1.length + 1 := pathNodes_length C path
  have hi_lt_nodes : (i : ℕ) < (pathNodes C path).length := by
    have : (i : ℕ) < ns.length := i.2
    omega
  have hj_lt_nodes : (j : ℕ) < (pathNodes C path).length := by
    have : (j : ℕ) < ns.length := j.2
    omega
  have hj_lt_len : (j : ℕ) < path.1.length := by
    have : (j : ℕ) < ns.length := j.2
    omega
  have hi_get : (pathNodes C path).get ⟨i, hi_lt_nodes⟩ = ns.get i := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp
    apply List.getElem_take'
    omega
  have hj_get : (pathNodes C path).get ⟨j, hj_lt_nodes⟩ = ns.get j := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp
    apply List.getElem_take'
    omega
  have heq' : (pathNodes C path).get ⟨i, hi_lt_nodes⟩ = (pathNodes C path).get ⟨j, hj_lt_nodes⟩ := by
    rw [hi_get, hneq, ← hj_get]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with (hij | heq_nat | hji)
  · exact ⟨⟨i, hi_lt_nodes⟩, ⟨j, hj_lt_nodes⟩, hij, hj_lt_len, heq'⟩
  · have : i = j := Fin.eq_of_val_eq heq_nat
    contradiction
  · have hi_lt_len : (i : ℕ) < path.1.length := by
      have : (i : ℕ) < ns.length := i.2
      omega
    exact ⟨⟨j, hj_lt_nodes⟩, ⟨i, hi_lt_nodes⟩, hji, hi_lt_len, heq'.symm⟩

omit [DecidableEq PropType] [IsNonInflationary V] in
/-- Remove the loop between two occurrences of the same node. The new edge list
is `take i ++ drop j`, so all edges before position `i` are kept and all edges
from position `j` onward are kept. We require `j < path.1.length` so that the
suffix is non-empty and the target `t` is preserved. -/
def removeLoop {s t : C.Node} (path : Path C s t)
    (i j : Fin (pathNodes C path).length) (hij : i < j)
    (hn : (pathNodes C path).get i = (pathNodes C path).get j)
    (hj_len : (j : ℕ) < path.1.length) : Path C s t :=
  ⟨path.1.take i ++ path.1.drop j, by
    rcases path.property with ⟨hp, _⟩ | ⟨hc, hh, hl⟩
    · -- The empty path has no duplicate nodes.
      exfalso
      have hp' : path.1.length = 0 := by simp [hp]
      have hlen1 : (pathNodes C path).length = 1 := by
        rw [pathNodes_length C path, hp']
      have hi0 : (i : ℕ) = 0 := by
        have h : (i : ℕ) < (pathNodes C path).length := i.2
        have : (pathNodes C path).length = 1 := hlen1
        omega
      have hj0 : (j : ℕ) = 0 := by
        have h : (j : ℕ) < (pathNodes C path).length := j.2
        have : (pathNodes C path).length = 1 := hlen1
        omega
      have hij' : (i : ℕ) < (j : ℕ) := hij
      omega
    · right
      refine ⟨?_, ?_, ?_⟩
      · -- Chain property of the concatenation.
        apply List.Chain'.append
        · exact hc.take i
        · exact hc.drop j
        · intro x hx y hy
          by_cases hi0 : (i : ℕ) = 0
          · -- `take i` is empty, so `hx` is contradictory.
            simp [hi0, List.getLast?_take] at hx
          · -- `take i` is non-empty; match its last edge with the first edge of `drop j`.
            have hlen_nodes : (pathNodes C path).length = path.1.length + 1 := pathNodes_length C path
            have hi_pos : (i : ℕ) > 0 := by omega
            have hi_eq_val : (i : ℕ) = (↑i - 1) + 1 := by omega
            have hi_pred_lt : (i : ℕ) - 1 < path.1.length := by omega
            have hx_eq : x = path.1[(i : ℕ) - 1]'(hi_pred_lt) := by
              have hne : path.1.take i ≠ [] := by
                apply List.ne_nil_of_length_pos
                simp
                omega
              rw [List.getLast?_eq_getLast hne] at hx
              have : x = (path.1.take i).getLast hne := by
                simp at hx ⊢
                exact hx.symm
              rw [this]
              have htake_len : (path.1.take i).length = (i : ℕ) := by
                apply List.length_take_of_le
                omega
              rw [List.getLast_eq_getElem]
              simp [htake_len, List.getElem_take]
            have hy_eq : y = path.1[(j : ℕ)]'(hj_len) := by
              have hne : path.1.drop j ≠ [] := by
                apply List.ne_nil_of_length_pos
                simp
                omega
              rw [List.head?_eq_head hne] at hy
              have : y = (path.1.drop j).head hne := by
                simp at hy ⊢
                exact hy.symm
              rw [this, List.head_drop]
            rw [hx_eq, hy_eq]
            have hi_eq : (pathNodes C path).get i = C.tgt (path.1[(i : ℕ) - 1]'(hi_pred_lt)) := by
              have h := pathNodes_get_succ_eq_tgt C path ((i : ℕ) - 1) hi_pred_lt
              have : (pathNodes C path).get i = (pathNodes C path).get ⟨((i : ℕ) - 1) + 1, by omega⟩ := by
                congr
                apply Fin.eq_of_val_eq
                simp [hi_pos]
                omega
              rw [this]
              exact h
            have hj_eq : (pathNodes C path).get j = C.src (path.1[(j : ℕ)]'(hj_len)) := by
              have h := pathNodes_get_eq_src C path (j : ℕ) j.2 hj_len
              have : (pathNodes C path).get j = (pathNodes C path).get ⟨((j : ℕ)), j.2⟩ := by
                simp [Fin.eta]
              rw [this]
              exact h.symm
            rw [← hi_eq, hn, ← hj_eq]
      · -- Head source is preserved.
        by_cases hi0 : (i : ℕ) = 0
        · -- New path starts at `drop j`; its first edge starts where the loop began.
          have h : (path.1.take i ++ path.1.drop j).head? = (path.1.drop j).head? := by
            simp [hi0]
          rw [h]
          rw [List.head?_drop]
          rw [Option.map_eq_some_iff]
          use path.1[(j : ℕ)]'(hj_len)
          constructor
          · rw [List.getElem?_eq_getElem hj_len]
          · have : (pathNodes C path).get j = s := by rw [← hn]; simp [pathNodes, hi0]
            rw [pathNodes_get_eq_src C path (j : ℕ) j.2 hj_len]
            simpa using this
        · -- New path starts inside `take i`; same first edge as the original.
          have hi_pos : (i : ℕ) > 0 := by omega
          have hne : path.1.take i ≠ [] := by
            apply List.ne_nil_of_length_pos
            simp
            omega
          have h : (path.1.take i ++ path.1.drop j).head? = path.1.head? := by
            have h1 : (path.1.take i ++ path.1.drop j).head? = (path.1.take i).head? := by
              rw [List.head?_append]
              have h_some : ∃ a, (path.1.take i).head? = some a := by
                rw [List.head?_eq_head hne]
                use (path.1.take i).head hne
              rcases h_some with ⟨a, ha⟩
              rw [ha]
              simp
            have h2 : (path.1.take i).head? = path.1.head? := by
              simp [List.head?_take, hi0]
            rw [h1, h2]
          rw [h]
          exact hh
      · -- Last target is preserved (the suffix is non-empty by `hj_len`).
        have hne : path.1.drop j ≠ [] := by
          apply List.ne_nil_of_length_pos
          simp
          omega
        have hlast : Option.map C.tgt (path.1.take i ++ path.1.drop j).getLast? = some t := by
          rw [List.getLast?_append_of_ne_nil _ hne]
          have h_drop : (path.1.drop j).getLast? = path.1.getLast? := by
            have h : path.1 = path.1.take j ++ path.1.drop j := by rw [List.take_append_drop]
            rw [← List.getLast?_append_of_ne_nil _ hne]
            rw [← h]
          rw [h_drop]
          exact hl
        simpa using hlast⟩

omit [DecidableEq PropType] [IsNonInflationary V] in
lemma removeLoop_length_le {s t : C.Node} (path : Path C s t)
    (i j : Fin (pathNodes C path).length) (hij : i < j)
    (hn : (pathNodes C path).get i = (pathNodes C path).get j)
    (hj_len : (j : ℕ) < path.1.length) :
    (removeLoop C path i j hij hn hj_len).1.length ≤ path.1.length - 1 := by
  simp [removeLoop]
  omega

omit [DecidableEq PropType] in
/-- The removed loop has trust at most `𝟙`, so the remaining path is at least as
trusted as the original. -/
lemma removeLoop_trust_le {s t : C.Node} (path : Path C s t)
    (i j : Fin (pathNodes C path).length) (hij : i < j)
    (hn : (pathNodes C path).get i = (pathNodes C path).get j)
    (hj_len : (j : ℕ) < path.1.length) :
    pathTrust C path ≤ pathTrust C (removeLoop C path i j hij hn hj_len) := by
  let es := path.1
  let slice := (es.drop i).take (j - i)
  have h_split : es = es.take i ++ slice ++ es.drop j := by
    have h2 : es.drop i = slice ++ es.drop j := by
      have h4 : es.drop j = (es.drop i).drop (j - i) := by
        rw [show (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) by omega]
        rw [List.drop_drop]
        all_goals simp
      rw [h4]
      rw [List.take_append_drop]
    conv_lhs => rw [show es = es.take i ++ es.drop i by rw [List.take_append_drop]]
    rw [h2]
    rw [List.append_assoc]
  have h_loop_trust : (slice.map C.trust).prod ≤ (𝟙 : V) :=
    listTrust_le_one C slice
  calc
    pathTrust C path = ((es.take i ++ slice ++ es.drop j).map C.trust).prod := by
      rw [← h_split]
      simp [pathTrust, es]
    _ = ((es.take i).map C.trust).prod ⊗ ((slice.map C.trust).prod ⊗ ((es.drop j).map C.trust).prod) := by
      simp [List.map_append, List.prod_append]
    _ ≤ ((es.take i).map C.trust).prod ⊗ ((𝟙 : V) ⊗ ((es.drop j).map C.trust).prod) := by
      have h : (slice.map C.trust).prod ⊗ ((es.drop j).map C.trust).prod ≤
          (𝟙 : V) ⊗ ((es.drop j).map C.trust).prod := mul_right_mono h_loop_trust
      apply mul_left_mono
      exact h
    _ = ((es.take i).map C.trust).prod ⊗ ((es.drop j).map C.trust).prod := by rw [one_mul]
    _ = ((es.take i ++ es.drop j).map C.trust).prod := by
      simp [List.map_append, List.prod_append]
    _ = pathTrust C (removeLoop C path i j hij hn hj_len) := by
      simp [pathTrust, removeLoop, es]

omit [DecidableEq PropType] in
/-- Any positive-terminated path can be reduced to one of length at most
`|Node|` whose trust is no smaller. -/
lemma PositiveTerminatedPathsLE_reduce_to_card {p : PropType} {n : C.Node} {k : ℕ}
    (σ : PositiveTerminatedPathsLE C p n k) :
    ∃ σ' : PositiveTerminatedPathsLE C p n (Fintype.card C.Node),
      positivePathTrust C σ'.property.left ≥ positivePathTrust C σ.property.left := by
  have h : ∀ (L : ℕ) (σ : PositiveTerminatedPathsLE C p n L),
    ∃ σ' : PositiveTerminatedPathsLE C p n (Fintype.card C.Node),
      positivePathTrust C σ'.property.left ≥ positivePathTrust C σ.property.left := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro σ
      by_cases hlen : σ.val.2.1.length ≤ Fintype.card C.Node
      · -- Already short enough.
        use ⟨⟨σ.val.1, σ.val.2⟩, ⟨σ.property.left, σ.property.right.1, hlen⟩⟩
      · -- Path is too long: remove a loop and apply the induction hypothesis.
        have hlen' : σ.val.2.1.length > Fintype.card C.Node := by omega
        rcases path_exists_duplicate_nodes C σ.val.2 hlen' with ⟨i, j, hij, hj_len, hn⟩
        let path' := removeLoop C σ.val.2 i j hij hn hj_len
        have hpos' : IsPositiveTerminatedPath C p path' := by
          rcases σ.property.left with ⟨hchain, hpos, hlp⟩
          rcases path'.property with ⟨hp', _⟩ | ⟨hc', _, _⟩
          · -- removeLoop cannot yield an empty path because i < j < σ.val.2.1.length.
            exfalso
            have h_empty : path'.1 = [] := hp'
            have h_len0 : path'.1.length = 0 := by simp [h_empty]
            have h_len : path'.1.length = i + (σ.val.2.1.length - j) := by
              simp [path', removeLoop]
              omega
            rw [h_len] at h_len0
            omega
          · refine ⟨?_, ?_, hlp⟩
            · exact hc'
            · intro e he
              apply hpos e
              have h_mem : e ∈ path'.1 := he
              have h_path' : path'.1 = (σ.val.2.1).take i ++ (σ.val.2.1).drop j := by
                simp [path', removeLoop]
              rw [h_path'] at h_mem
              exact Or.elim (List.mem_append.mp h_mem)
                (List.mem_of_mem_take ·)
                (List.mem_of_mem_drop ·)
        have hne' : path'.1 ≠ [] := by
          have h_len : path'.1.length = i + (σ.val.2.1.length - j) := by
            simp [path', removeLoop]
            omega
          have hj_lt : j < σ.val.2.1.length := hj_len
          have : path'.1.length > 0 := by
            rw [h_len]
            omega
          apply List.ne_nil_of_length_pos
          exact this
        have hlen'' : path'.1.length ≤ σ.val.2.1.length - 1 := by
          apply removeLoop_length_le C
        let σ_short : PositiveTerminatedPathsLE C p n (σ.val.2.1.length - 1) :=
          ⟨⟨σ.val.1, path'⟩, ⟨hpos', hne', hlen''⟩⟩
        have hlt2 : σ.val.2.1.length - 1 < L := by
          have h1 : σ.val.2.1.length ≤ L := σ.property.right.2
          have h2 : σ.val.2.1.length > Fintype.card C.Node := hlen'
          have h3 : Fintype.card C.Node ≥ 0 := by omega
          omega
        rcases ih (σ.val.2.1.length - 1) hlt2 σ_short with ⟨σ'', hσ''⟩
        use σ''
        apply le_trans _ hσ''
        simp [positivePathTrust, σ_short, path']
        apply removeLoop_trust_le C σ.val.2 i j hij hn
  exact h k σ

/-- Any path longer than `|Node|` repeats a node.  Under non-inflationarity the
loop can be removed without decreasing the join, so paths of length at most
`|Node|` suffice. -/
theorem PhiPos_stabilizes (p : PropType) (n : C.Node) {k : ℕ}
    (hk : k ≥ Fintype.card C.Node) :
    (PhiPos C p)^[k] ⊥ n = (PhiPos C p)^[Fintype.card C.Node] ⊥ n := by
  rw [PhiPos_iter_eq_paths, PhiPos_iter_eq_paths]
  apply le_antisymm
  · -- LHS ≤ RHS: loop elimination gives a short path with no smaller trust.
    apply iSup_le
    intro σ
    rcases PositiveTerminatedPathsLE_reduce_to_card C σ with ⟨σ', hle⟩
    exact le_trans hle (le_iSup (fun τ => positivePathTrust C τ.property.left) σ')
  · -- RHS ≤ LHS: paths counted by the smaller bound are also counted by `k`.
    apply iSup_le
    intro σ
    have hle : σ.val.2.1.length ≤ k := by linarith [σ.property.right.2, hk]
    let σ' : PositiveTerminatedPathsLE C p n k :=
      ⟨⟨σ.val.1, σ.val.2⟩, ⟨σ.property.left, σ.property.right.1, hle⟩⟩
    exact le_iSup (fun τ => positivePathTrust C τ.property.left) σ'

/-- The least fixed point of `PhiPos p` is reached in at most `|Node|` steps. -/
theorem lfp_PhiPos_eq_iter (p : PropType) (n : C.Node) :
    OrderHom.lfp ⟨PhiPos C p, PhiPos_monotone C p⟩ n =
    (PhiPos C p)^[Fintype.card C.Node] ⊥ n := by
  rw [fixedPoints.lfp_eq_sSup_iterate ⟨PhiPos C p, PhiPos_monotone C p⟩
    (PhiPos_omegaScottContinuous C p)]
  have h_stab : ∀ m, ((PhiPos C p)^[m] ⊥) n ≤ ((PhiPos C p)^[Fintype.card C.Node] ⊥) n := by
    intro m
    by_cases h : m ≤ Fintype.card C.Node
    · -- Iterates are monotone in the step count.
      have hmono : Monotone (fun k => (PhiPos C p)^[k] ⊥) := by
        apply Monotone.monotone_iterate_of_le_map
        · exact PhiPos_monotone C p
        · exact bot_le
      have hle : (PhiPos C p)^[m] ⊥ ≤ (PhiPos C p)^[Fintype.card C.Node] ⊥ :=
        hmono (show m ≤ Fintype.card C.Node by omega)
      exact hle n
    · -- Beyond `|Node|` the iterate is stable.
      have hk : Fintype.card C.Node ≤ m := by omega
      rw [PhiPos_stabilizes C p n hk]
  apply le_antisymm
  · -- The supremum is bounded by the stable iterate.
    rw [iSup_apply]
    apply iSup_le
    intro m
    exact h_stab m
  · -- The stable iterate participates in the supremum.
    rw [iSup_apply]
    exact le_iSup (fun (m : ℕ) => ((PhiPos C p)^[m] ⊥) n) (Fintype.card C.Node)

end Stabilization

section Support

variable [IsNonInflationary V]

/-- Positive support of proposition `p` in `C`: the join over all nodes of the
least fixed point of positive propagation. -/
def supp (p : PropType) : V :=
  ⨆ (n : C.Node), OrderHom.lfp ⟨PhiPos C p, PhiPos_monotone C p⟩ n

/-- Negative support (refutation) of proposition `p` in `C`. -/
def nsupp (p : PropType) : V :=
  ⨆ (n : C.Node), OrderHom.lfp ⟨PhiNeg C p, PhiNeg_monotone C p⟩ n

/-- The least fixed point of `PhiPos p` is the join over positive-terminated
paths of length at most `|Node|`. -/
theorem lfp_PhiPos_eq_supp_le_N (p : PropType) (n : C.Node) :
    OrderHom.lfp ⟨PhiPos C p, PhiPos_monotone C p⟩ n =
    ⨆ (σ : PositiveTerminatedPathsLE C p n (Fintype.card C.Node)), positivePathTrust C σ.property.left := by
  rw [lfp_PhiPos_eq_iter C p n]
  exact PhiPos_iter_eq_paths C p (Fintype.card C.Node) n

end Support

end OCNLean
