import Canon.Published2.FiberAction
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Tests for vector spaces as a module category over representations
-/

namespace Published2.FiberAction.Sanity

open CategoryTheory MonoidalCategory MonoidalLeftAction

open scoped TensorProduct

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G]

attribute [local instance] fiberAction

/-- A representation acts on vector spaces by the tensor product with its vector space. -/
theorem obj_eq (X : FDRep k G) (m : FGModuleCat.{u} k) : X ⊙ₗ m = X.V ⊗ m := rfl

/-- A representation of dimension `d` multiplies the dimension of a vector space by `d`. -/
theorem finrank_obj (X : FDRep k G) (m : FGModuleCat.{u} k) :
    Module.finrank k (X ⊙ₗ m : FGModuleCat.{u} k) = Module.finrank k X.V * Module.finrank k m :=
  Module.finrank_tensorProduct

/-- A morphism of representations acts by the tensor product with its linear map. -/
theorem homLeft_tmul {X Y : FDRep k G} (f : X ⟶ Y) (m : FGModuleCat.{u} k) (x : X.V) (w : m) :
    (f ⊵ₗ m).hom.hom (x ⊗ₜ[k] w) = f.hom.hom.hom x ⊗ₜ[k] w := rfl

/-- A linear map is acted on by the tensor product with the identity of the representation. -/
theorem homRight_tmul (X : FDRep k G) {m n : FGModuleCat.{u} k} (f : m ⟶ n) (x : X.V) (w : m) :
    (X ⊴ₗ f).hom.hom (x ⊗ₜ[k] w) = x ⊗ₜ[k] f.hom.hom w := rfl

/-- The associativity constraint moves the brackets. -/
theorem assoc_tmul (X Y : FDRep k G) (m : FGModuleCat.{u} k) (x : X.V) (y : Y.V) (w : m) :
    (αₗ X Y m).hom.hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] w) = x ⊗ₜ[k] (y ⊗ₜ[k] w) := rfl

/-- The unit constraint multiplies a vector by a scalar. -/
theorem unit_tmul (m : FGModuleCat.{u} k) (c : k) (w : m) :
    (λₗ[FDRep k G] m).hom.hom.hom (c ⊗ₜ[k] w) = c • w := rfl

/-- The action of the group is forgotten: a representation and the trivial one on the same space act
on a vector space with the same result. -/
theorem obj_eq_of_space {X Y : FDRep k G} (h : X.V = Y.V) (m : FGModuleCat.{u} k) :
    X ⊙ₗ m = Y ⊙ₗ m :=
  congrArg (· ⊗ m) h

end Published2.FiberAction.Sanity
