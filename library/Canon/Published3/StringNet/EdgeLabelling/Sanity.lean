import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Published3.StringNet.EdgeLabelling
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tests for the labellings of the edges of a lattice with boundary

* Their number is the product of the ranks of the two categories, one for every edge.
* They are as many as the dimension of the space of states of the edges.
* In the toric code every bulk edge has two labels, an edge of the one boundary has two and an edge
  of the other boundary has one.
-/

namespace Published3.EdgeLabellingSanity

open CategoryTheory CategoryTheory.Limits TensorCat
open scoped TensorProduct

universe v u v₂ u₂

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] (M : Type u₂) [Category.{v₂} M]
  [HasZeroMorphisms M] (E W : Type*)

/-- Value. With finitely many edges there are `r ^ e * s ^ w` labellings, for the ranks `r` and `s`
of the two categories and the numbers `e` and `w` of bulk and boundary edges. -/
theorem card_edgeLabelling [Finite E] [Finite W] :
    Nat.card (EdgeLabelling C M E W) = rank C ^ Nat.card E * rank M ^ Nat.card W := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun]
  rfl

/-- Property. The labellings are as many as the dimension of the space of states of the edges, which
has the simple objects as basis on every edge. -/
theorem finrank_edge_states (k : Type*) [Field k] [Finite E] [Finite W] [Finite (SimpleClass C)]
    [Finite (SimpleClass M)] :
    Module.finrank k ((⨂[k] _ : E, (SimpleClass C → k)) ⊗[k] (⨂[k] _ : W, (SimpleClass M → k))) =
      Nat.card (EdgeLabelling C M E W) := by
  rw [Module.finrank_eq_nat_card_basis ((Basis.piTensorProduct fun _ : E =>
    Pi.basisFun k (SimpleClass C)).tensorProduct (Basis.piTensorProduct fun _ : W =>
      Pi.basisFun k (SimpleClass M)))]

/-- Example. In the toric code the edges of the bulk carry the two simple objects of the category of
vector spaces graded by a group with two elements.  On the boundary given by this category itself
the edges carry the same two objects, and on the boundary given by the category of vector spaces
they carry the one simple object of the latter. -/
theorem card_edgeLabelling_toricCode (E W : Type*) [Finite E] [Finite W] :
    Nat.card (EdgeLabelling (VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))
        (VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)) E W) = 2 ^ (Nat.card E + Nat.card W) ∧
      Nat.card (EdgeLabelling (VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))
        (VecG ℚ (1 : groupCohomology.mulCocycles₃ Unit ℚˣ)) E W) = 2 ^ Nat.card E := by
  rw [card_edgeLabelling, card_edgeLabelling, VecG.rank_eq, VecG.rank_eq, pow_add]
  simp

end Published3.EdgeLabellingSanity
