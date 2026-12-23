import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.RingTheory.Finiteness.Defs
import Canon.TensorCat.Pivotal

/-!
# Additive spherical categories and non-degeneracy

Barrett and Westbury work with spherical categories that are linear over a field: the field is
the endomorphism ring of the unit object, all morphism spaces are finite-dimensional, and
composition and tensor product are bilinear. Such a category is non-degenerate when the trace
pairing `Θ(f, g) = leftTrace (f ≫ g)` between the morphisms `X ⟶ Y` and the morphisms `Y ⟶ X`
is non-degenerate for all objects `X` and `Y`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- An additive spherical category over the field `k`: a spherical pivotal category that is
`k`-linear, with composition and tensor product bilinear, such that the scalars are exactly the
endomorphisms of the unit object and every morphism space is finite-dimensional.

See more: barrett-westbury-pl-invariants p.6
Convention: the ground field is a parameter `k` with `k → End (𝟙_ C)` bijective, instead of the ring `End (𝟙_ C)` itself; the pivotal structure need not be strict; the source's finite generation of the Hom groups, which, as we formalise it, fails in Lean over a field of characteristic zero, is read as their finite dimension over `k`. -/
class IsAdditiveSpherical (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] : Prop extends IsSpherical C where
  /-- The scalars are exactly the endomorphisms of the unit object. -/
  algebraMap_bijective : Function.Bijective (algebraMap k (End (𝟙_ C)))
  /-- Every morphism space is finite-dimensional. -/
  finite_hom (X Y : C) : Module.Finite k (X ⟶ Y)

/-- A pivotal category with additive composition and tensor product is non-degenerate when, for
all objects `X` and `Y`, the pairing `Θ(f, g) = leftTrace (f ≫ g)` of the morphisms
`f : X ⟶ Y` with the morphisms `g : Y ⟶ X` is non-degenerate: a morphism whose pairing with
every morphism in the opposite direction vanishes is zero, in either argument.

See more: barrett-westbury-pl-invariants p.7
Convention: the condition is stated for every pivotal category with additive composition and tensor product; the source defines it for additive spherical categories only. -/
def IsNonDegenerate (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] : Prop :=
  ∀ X Y : C,
    (∀ f : X ⟶ Y, (∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) → f = 0) ∧
      (∀ g : Y ⟶ X, (∀ f : X ⟶ Y, PivotalCategoryB.leftTrace (f ≫ g) = 0) → g = 0)

end CategoryTheory
