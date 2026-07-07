/-
# Quantales for Open Context Networks

This file defines a **quantale** as a complete lattice equipped with a
commutative, associative monoidal product `⊗` and unit `𝟙` such that `⊗`
distributes over arbitrary joins in both arguments.  We also require an internal
hom `⊸` (residuation), which holds for all three canonical instantiations of the
OCN paper.

For the paper, the trust order is the lattice order itself: a larger value
means higher trust.

This corresponds to the quantale structure used in Definition 4.1 and the
three canonical examples of Section 5.2.
-/

import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Basic

namespace OCNLean

universe u

/-- A commutative unital quantale with an internal hom (residuation).

This is the value structure used for quantale-valued trust in the OCN paper.
The three canonical instantiations (Boolean, Gödel, probabilistic product) are
all commutative and residuated, so this class covers them. -/
class Quantale (V : Type u) extends CompleteLattice V, Mul V, One V where
  /-- Associativity of the product. -/
  mul_assoc (a b c : V) : (a * b) * c = a * (b * c)
  /-- Commutativity of the product. -/
  mul_comm (a b : V) : a * b = b * a
  /-- Left unit. -/
  one_mul (a : V) : 1 * a = a
  /-- Right unit. -/
  mul_one (a : V) : a * 1 = a
  /-- Left distributivity: `a ⊗ ⋁ᵢ bᵢ = ⋁ᵢ (a ⊗ bᵢ)`. -/
  left_distrib {a : V} {ι : Type u} {b : ι → V} : a * (⨆ i, b i) = ⨆ i, a * b i
  /-- Right distributivity: `(⋁ᵢ aᵢ) ⊗ b = ⋁ᵢ (aᵢ ⊗ b)`. -/
  right_distrib {ι : Type u} {a : ι → V} {b : V} : (⨆ i, a i) * b = ⨆ i, a i * b
  /-- Internal hom / residuation. -/
  imp : V → V → V
  /-- Galois connection characterizing the internal hom:
  `a ⊗ b ≤ c ↔ b ≤ a ⊸ c`. -/
  mul_le_imp_iff {a b c : V} : a * b ≤ c ↔ b ≤ imp a c
  /-- The multiplicative unit coincides with the lattice top.  This reflects
  the paper's trust convention: the empty path contributes complete trust. -/
  one_eq_top : (1 : V) = ⊤

export Quantale (left_distrib right_distrib mul_comm imp mul_le_imp_iff)

set_option quotPrecheck false

/-- The multiplicative unit of the quantale, written `𝟙` in the paper. -/
scoped[OCNLean] notation "𝟙" => (1 : _)

/-- The paper uses `⊗` for the quantale product. -/
scoped[OCNLean] infixl:70 " ⊗ " => HMul.hMul

/-- The paper uses `⊸` for the internal hom (residuation). -/
scoped[OCNLean] infixr:60 " ⊸ " => Quantale.imp

variable {V : Type u} [Q : Quantale V]

/-- The dual join `⅋` (par) from linear logic; not used in the core OCN paper
but available for future extensions. -/
def parr (v w : V) : V := sInf {u | v ≤ u ⊸ w}

/-- The paper uses `⅋` for the dual join. -/
scoped[OCNLean] infixl:65 " ⅋ " => parr

attribute [simp] left_distrib right_distrib

lemma left_distrib_sSup (a : V) (S : Set V) :
    a ⊗ sSup S = sSup ((fun x => a ⊗ x) '' S) := by
  have h1 : sSup S = @iSup V S (@CompleteLattice.toSupSet V (@Quantale.toCompleteLattice V _))
      (fun x => (x : V)) := by
    rw [sSup_eq_iSup']
  have h2 : sSup ((fun x => a ⊗ x) '' S) = @iSup V S (@CompleteLattice.toSupSet V (@Quantale.toCompleteLattice V _))
      (fun x => a ⊗ (x : V)) := by
    rw [sSup_image]
    rw [← iSup_subtype'']
  rw [h1, h2]
  exact @Quantale.left_distrib V Q a S (fun x => (x : V))

lemma left_distrib_iSup {ι : Type*} (a : V) (f : ι → V) :
    a ⊗ (⨆ i, f i) = ⨆ i, a ⊗ f i := by
  have h1 : ⨆ i, f i = sSup (Set.range f) := by rw [sSup_range]
  have h2 : ⨆ i, a ⊗ f i = sSup (Set.range (fun i => a ⊗ f i)) := by rw [sSup_range]
  rw [h1, h2]
  rw [left_distrib_sSup]
  have h3 : (fun x => a ⊗ x) '' Set.range f = Set.range (fun i => a ⊗ f i) := by
    ext y
    simp [Set.mem_image, Set.mem_range]
  rw [h3]

lemma right_distrib_iSup {ι : Type*} (f : ι → V) (a : V) :
    (⨆ i, f i) ⊗ a = ⨆ i, f i ⊗ a := by
  simp [mul_comm, left_distrib_iSup]

/-- The tensor product of two suprema is bounded by `c` as soon as every
pairwise product is bounded by `c`. -/
lemma iSup_mul_iSup_le {ι κ : Type*} {f : ι → V} {g : κ → V} {c : V}
    (h : ∀ i j, f i ⊗ g j ≤ c) : (⨆ i, f i) ⊗ (⨆ j, g j) ≤ c := by
  calc
    (⨆ i, f i) ⊗ (⨆ j, g j) = ⨆ i, f i ⊗ (⨆ j, g j) := by rw [right_distrib_iSup]
    _ = ⨆ i, ⨆ j, f i ⊗ g j := by simp [left_distrib_iSup]
    _ ≤ c := by
      apply iSup_le
      intro i
      apply iSup_le
      intro j
      exact h i j

/-- Every quantale carries a canonical monoid structure. -/
instance Quantale.toMonoid (V : Type u) [Quantale V] : Monoid V where
  mul_assoc := Quantale.mul_assoc
  one_mul := Quantale.one_mul
  mul_one := Quantale.mul_one

/-- A two-element index type living in the same universe as `V`, used to
reduce binary joins to arbitrary joins. -/
private abbrev Two := ULift.{u, 0} Bool

/-- The two values of `Two`. -/
private def twoFalse : Two := ULift.up false
private def twoTrue  : Two := ULift.up true

private lemma iSup_two_eq {f : Two → V} :
    (⨆ t, f t) = f twoFalse ⊔ f twoTrue := by
  apply le_antisymm
  · apply iSup_le
    intro t
    cases t with | up b =>
      cases b
      · simp [twoFalse, le_sup_left]
      · simp [twoTrue, le_sup_right]
  · apply sup_le
    · apply le_iSup f twoFalse
    · apply le_iSup f twoTrue

/-- Binary joins are a special case of arbitrary joins over `Two`. -/
private lemma sup_eq_iSup_two (x y : V) : x ⊔ y = ⨆ t : Two, if t.down then y else x := by
  rw [iSup_two_eq]
  simp [twoFalse, twoTrue]

/-- Left distributivity over a binary join. -/
lemma left_distrib_binary (a x y : V) : a ⊗ (x ⊔ y) = (a ⊗ x) ⊔ (a ⊗ y) := by
  calc
    a ⊗ (x ⊔ y) = a ⊗ (⨆ t : Two, if t.down then y else x) := by rw [sup_eq_iSup_two x y]
    _ = ⨆ t : Two, a ⊗ (if t.down then y else x) := by rw [left_distrib]
    _ = (a ⊗ x) ⊔ (a ⊗ y) := by
      rw [iSup_two_eq]
      simp [twoFalse, twoTrue]

/-- Right distributivity over a binary join. -/
lemma right_distrib_binary (x y a : V) : (x ⊔ y) ⊗ a = (x ⊗ a) ⊔ (y ⊗ a) := by
  calc
    (x ⊔ y) ⊗ a = (⨆ t : Two, if t.down then y else x) ⊗ a := by rw [sup_eq_iSup_two x y]
    _ = ⨆ t : Two, (if t.down then y else x) ⊗ a := by rw [right_distrib]
    _ = (x ⊗ a) ⊔ (y ⊗ a) := by
      rw [iSup_two_eq]
      simp [twoFalse, twoTrue]

/-- Multiplication is monotone in the right argument. -/
lemma mul_right_mono {a x y : V} (h : x ≤ y) : x ⊗ a ≤ y ⊗ a := by
  have h1 : x ⊔ y = y := by
    apply le_antisymm
    · apply sup_le_iff.mpr ⟨h, le_refl y⟩
    · apply le_sup_right
  calc
    x ⊗ a ≤ (x ⊗ a) ⊔ (y ⊗ a) := le_sup_left
    _ = (x ⊔ y) ⊗ a := (right_distrib_binary x y a).symm
    _ = y ⊗ a := by rw [h1]

/-- Multiplication is monotone in the left argument. -/
lemma mul_left_mono {a x y : V} (h : x ≤ y) : a ⊗ x ≤ a ⊗ y := by
  have h1 : x ⊔ y = y := by
    apply le_antisymm
    · apply sup_le_iff.mpr ⟨h, le_refl y⟩
    · apply le_sup_right
  calc
    a ⊗ x ≤ (a ⊗ x) ⊔ (a ⊗ y) := le_sup_left
    _ = a ⊗ (x ⊔ y) := (left_distrib_binary a x y).symm
    _ = a ⊗ y := by rw [h1]

/-- Multiplication by bottom on the right yields bottom. -/
lemma mul_bot (a : V) : a ⊗ ⊥ = ⊥ := by
  apply le_antisymm
  · rw [mul_le_imp_iff]
    exact bot_le
  · exact bot_le

/-- Multiplication by bottom on the left yields bottom. -/
lemma bot_mul (a : V) : ⊥ ⊗ a = ⊥ := by
  rw [mul_comm]
  exact mul_bot a

end OCNLean
