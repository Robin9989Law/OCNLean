/-
# Open Context Networks: Basic Definitions

This file defines the raw structure of an Open Context Network (OCN) over a
quantale `V` of trust values and a type `PropType` of propositions.  It also
defines finite paths and the trust accumulated along a path.
-/

import OCNLean.Quantale.Basic
import OCNLean.Uncertainty.Opinion
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.Set.Finite.Basic

namespace OCNLean

universe u v w x

/-- An Open Context Network.

The tuple is `(Node, Edge, src, tgt, rel, InPorts, OutPorts, λ, τ, ν, ≻, ⊥)` where

* `Node` and `Edge` are finite sets of nodes and edges;
* `src`, `tgt`, `rel` give the source, target and relation label of an edge;
* `InputPort` and `OutputPort` are input/output interface ports;
* `lambda` labels nodes and ports by propositions;
* `trust : Edge → V` gives the quantale-valued trust of an edge;
* `unc : Edge → SubjectiveOpinion` gives the evidential uncertainty attached to
  an edge;
* `positiveRel` and `contradictionRel` classify relation labels.

This corresponds to Definition 5.1 of the paper. -/
structure OCN (V : Type v) [Quantale V] (PropType : Type w) (Rel : Type u) where
  Node : Type x
  Edge : Type x
  nodeFintype : Fintype Node
  edgeFintype : Fintype Edge
  src : Edge → Node
  tgt : Edge → Node
  rel : Edge → Rel
  InputPort : Type x
  OutputPort : Type x
  inputPortFintype : Fintype InputPort
  outputPortFintype : Fintype OutputPort
  lambda : (InputPort ⊕ OutputPort ⊕ Node) → PropType
  trust : Edge → V
  unc : Edge → SubjectiveOpinion
  positiveRel : Rel → Prop
  contradictionRel : Rel → Prop

attribute [instance] OCN.nodeFintype OCN.edgeFintype
attribute [instance] OCN.inputPortFintype OCN.outputPortFintype

variable {Rel : Type u} {V : Type v} [Quantale V] {PropType : Type w}
  (C : OCN V PropType Rel)

/-- A path from `s` to `t` in `C` is a list of edges whose consecutive
source/target nodes match and whose endpoints are `s` and `t`. -/
def Path (s t : C.Node) : Type _ :=
  { es : List C.Edge //
      (es = [] ∧ s = t) ∨
      (es.Chain' (fun e e' => C.tgt e = C.src e') ∧
       es.head?.map C.src = some s ∧
       es.getLast?.map C.tgt = some t) }

/-- The empty path at a node. -/
def Path.empty (n : C.Node) : Path C n n :=
  ⟨[], Or.inl ⟨rfl, rfl⟩⟩

/-- Trust accumulated along a path is the product of edge trusts; the empty path
contributes the quantale unit `𝟙`. -/
def pathTrust {s t : C.Node} (p : Path C s t) : V :=
  (p.1.map C.trust).prod

@[simp]
lemma pathTrust_empty (n : C.Node) : pathTrust C (Path.empty C n) = 𝟙 := by
  simp [pathTrust, Path.empty]

end OCNLean
