import Canon.Algebra.Homology.ExtAlgebra
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The action of the Ext algebra of the unit object

In a multitensor category tensoring with a fixed object is exact, because the category is rigid,
and sends the unit object to that object.  So the Ext algebra of the unit object acts on the
self-extensions of every object.

## Main definitions

* `TensorCat.unitExtAction k X`: the homomorphism `Ext^•(1, 1) → Ext^•(X, X)`, `f ↦ f ⊗ id_X`.
-/

noncomputable section

universe w t v u

open CategoryTheory MonoidalCategory Abelian

namespace TensorCat

variable (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] (X : C)

include k in
/-- In a multitensor category the tensor product with a fixed object is exact. -/
theorem preservesFiniteLimits_and_colimits_tensorRight :
    Limits.PreservesFiniteLimits (tensorRight X) ∧
      Limits.PreservesFiniteColimits (tensorRight X) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact ⟨preservesFiniteLimits_tensorRight_of_hasLeftDual X,
    preservesFiniteColimits_tensorRight_of_hasRightDual X⟩

/-- The homomorphism of graded algebras `φ_X : Ext^•(1, 1) → Ext^•(X, X)`, `f ↦ f ⊗ id_X`, induced
by the exact functor `- ⊗ X` and the isomorphism `1 ⊗ X ≅ X`, in a multitensor category over a
field `k`.  Through it and the Yoneda product `Ext^•(X, X)` is a module over the Ext algebra of
the unit object, `a • u = φ_X a * u`.

See more: etingof-ostrik-finite-tensor-categories p.10
See more: standard textbooks
Convention: the category is any multitensor category, wider than the finite tensor categories of the source; the product is the composite, `f * g` being `g` followed by `f`. -/
def unitExtAction [HasExt.{w} C] : ExtAlgebra (𝟙_ C) →ₐ[k] ExtAlgebra X :=
  haveI : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  haveI : MonoidalLinear k C := IsMultitensor.monoidalLinear
  haveI := (preservesFiniteLimits_and_colimits_tensorRight k X).1
  haveI := (preservesFiniteLimits_and_colimits_tensorRight k X).2
  ExtAlgebra.mapTo k (tensorRight X) (λ_ X)

end TensorCat
