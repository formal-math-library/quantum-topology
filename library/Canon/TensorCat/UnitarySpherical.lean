import Canon.TensorCat.UnitaryEquivalence
import Canon.TensorCat.UnitaryPivotal

/-!
# Unitary fusion categories with their canonical spherical structure

A unitary fusion category is a fusion category over `ℂ` that is a C*-tensor category. The dagger
and the duals induce a pivotal structure; when this is spherical it is the canonical spherical
structure, in which all simple objects have positive dimension.

## Main definitions

* `TensorCat.IsUnitarySphericalFusion C`: a unitary fusion category with this structure.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

/-- The fusion category `C` with its dagger and its pivotal structure is a **unitary fusion
category with its canonical spherical structure**: it is a C*-fusion category, the pivotal
structure is spherical, and it is the one that the dagger and the chosen duals induce: the
adjoint of the coevaluation of every object `X` is the evaluation of `X*` composed with the
pivotal isomorphism of `X`, `coev_X† = ev_{X*} ∘ (φ_X ⊗ 1)`.

See more: barenz-barrett-dichromatic-state-sum p.33
See more: chen-standard-lambda-lattices p.33
Convention: unitary means C*-fusion; the duals are Mathlib's right duals, a choice of them for which the pivotal structure of the dagger is spherical. -/
class IsUnitarySphericalFusion (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C]
    [DaggerCategory C] : Prop extends IsCStarFusion C, IsSpherical C where
  /-- The adjoint of the coevaluation of `X` is the evaluation of `X*` composed with the pivotal
  isomorphism of `X`. -/
  dagger_coevaluation : ∀ X : C, dagger (η_ X (Xᘁ : C)) =
    (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)

/-- The pivotal structure of a unitary fusion category with its canonical spherical structure is
unitary. -/
theorem IsUnitarySphericalFusion.isUnitaryPivotal {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C]
    [DaggerCategory C] [h : IsUnitarySphericalFusion C] : IsUnitaryPivotal C :=
  h.dagger_coevaluation

end TensorCat
