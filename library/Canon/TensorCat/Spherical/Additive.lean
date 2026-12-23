import Canon.TensorCat.AdditiveSpherical

/-!
# Additive spherical categories

Barrett and Westbury's additive spherical categories are the spherical categories that are
linear over a field: composition and tensor product are bilinear, the field is the ring of
endomorphisms of the unit object, and all morphism spaces are finite-dimensional.  The three
conditions on a pivotal category that is linear over a field `k` are stated here as one
proposition; it is equivalent to the class `CategoryTheory.IsAdditiveSpherical`.

## Main definitions

* `CategoryTheory.IsAdditiveSphericalCategory k C`: the pivotal category `C`, linear over the
  field `k`, is an additive spherical category.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- An additive spherical category over the field `k`: a pivotal category, linear over `k` with
bilinear composition and tensor product, in which the left and the right trace of every
endomorphism agree, the scalars are exactly the endomorphisms of the unit object, and every
morphism space is finite-dimensional.

See more: barrett-westbury-pl-invariants p.6
See more: barrett-westbury-pl-invariants p.5
Convention: the ground field is a parameter `k` with `k → End (𝟙_ C)` bijective, not the ring `F = End (𝟙_ C)` itself; the pivotal structure need not be strict (Mathlib's right duals, a monoidal isomorphism `X ≅ Xᘁᘁ`); additivity of the duality follows from that of the tensor product. -/
def IsAdditiveSphericalCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] : Prop :=
  IsSpherical C ∧ Function.Bijective (algebraMap k (End (𝟙_ C))) ∧
    ∀ X Y : C, Module.Finite k (X ⟶ Y)

end CategoryTheory
