import Canon.TensorCat.AdditiveSpherical

/-!
# Non-degenerate spherical categories

An additive spherical category is non-degenerate when, for all objects `X` and `Y`, the trace
pairing `Θ(f, g) = tr_L (f ∘ g)` between the morphisms `X ⟶ Y` and the morphisms `Y ⟶ X` is
non-degenerate.  The condition on the pairing alone, in every pivotal category with additive
composition and tensor product, is `CategoryTheory.IsNonDegenerate`; here the additive spherical
categories that satisfy it are given their name.

## Main definitions

* `CategoryTheory.IsNonDegenerateSpherical k C`: the pivotal category `C`, linear over the field
  `k`, is a non-degenerate spherical category.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- A non-degenerate spherical category over the field `k`: an additive spherical category in
which, for all objects `X` and `Y`, the trace pairing `Θ(f, g) = tr_L (f ∘ g)` of the morphisms
`f : X ⟶ Y` with the morphisms `g : Y ⟶ X` is non-degenerate: a morphism that pairs to zero
with every morphism in the opposite direction is zero, in either argument.

See more: barrett-westbury-pl-invariants p.7
Convention: the ground field is a parameter `k` with `k → End (𝟙_ C)` bijective, not the ring `F = End (𝟙_ C)` itself, and the pivotal structure need not be strict, as for `CategoryTheory.IsAdditiveSpherical`. -/
def IsNonDegenerateSpherical (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] : Prop :=
  IsAdditiveSpherical k C ∧ ∀ X Y : C,
    (∀ f : X ⟶ Y, (∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (g ≫ f) = 0) → f = 0) ∧
      (∀ g : Y ⟶ X, (∀ f : X ⟶ Y, PivotalCategoryB.leftTrace (g ≫ f) = 0) → g = 0)

end CategoryTheory
