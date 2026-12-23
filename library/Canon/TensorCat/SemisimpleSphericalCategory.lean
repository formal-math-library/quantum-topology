/-
Semisimple spherical categories, in the sense of Barrett and Westbury.
-/
import Canon.TensorCat.SemisimpleSpherical

/-!
# Semisimple spherical categories, as a property of an additive spherical category

`CategoryTheory.IsSemisimpleSphericalCategory k C` says that the pivotal `k`-linear category `C`
is a semisimple spherical category in the sense of Barrett and Westbury: an additive spherical
category that is non-degenerate and is split by a set of non-zero, pairwise non-isomorphic
objects. Direct sums and kernels need not exist; the members of the set turn out to be the
objects whose endomorphisms are the scalars, one from each isomorphism class.
-/

namespace CategoryTheory

open MonoidalCategory
open scoped TensorProduct

universe w v u

open Classical in
/-- A semisimple spherical category over the field `k` is an additive spherical category (a
spherical category, linear over `k`, whose unit object has the scalars as its endomorphisms and
whose morphism spaces are finite-dimensional) that is non-degenerate and has a set `J` of
objects, with non-zero endomorphism rings and pairwise non-isomorphic, that splits it: for all
objects `X` and `Y`, the linear map from the direct sum over `a ∈ J` of the spaces
`(X ⟶ a) ⊗ (a ⟶ Y)` to `X ⟶ Y` that sends `f ⊗ g` to the composite `f ≫ g` is a bijection.

Convention: the field `F = End (𝟙_ C)` of the source is the parameter `k`, which acts on the morphism spaces and maps bijectively onto `End (𝟙_ C)`.

See more: barrett-westbury-pl-invariants p.8
See more: barrett-westbury-pl-invariants p.8 -/
def IsSemisimpleSphericalCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] : Prop :=
  IsAdditiveSpherical k C ∧ IsNonDegenerate C ∧
    ∃ J : Set C, (∀ a : J, Nontrivial (End (a : C))) ∧
      (∀ a b : J, Nonempty ((a : C) ≅ (b : C)) → a = b) ∧
      ∀ X Y : C, Function.Bijective
        (DirectSum.toModule k J (X ⟶ Y) fun a => TensorProduct.lift (Linear.comp X (a : C) Y))

end CategoryTheory
