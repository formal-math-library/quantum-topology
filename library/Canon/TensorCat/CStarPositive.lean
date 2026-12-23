import Canon.TensorCat.Unitary

/-!
# C*-positive daggers

A dagger on a complex linear category is C*-positive when it satisfies the positivity law of
C*-categories: every morphism of the form `f† ∘ f` is of the form `g† ∘ g` for an endomorphism
`g`. For the adjoint of linear maps between finite-dimensional Hilbert spaces this is the
existence of the square root of a positive operator. The law of `TensorCat.IsUnitaryFusion` that
`f† ∘ f = 0` only for `f = 0` does not imply it: a dagger whose sign is twisted by a multiplicative
sign of the objects satisfies that law and is not C*-positive.

## Main definitions

* `TensorCat.IsCStarPositive C`: the dagger of `C` satisfies the positivity law of C*-categories.
-/

universe v u

namespace TensorCat

open CategoryTheory DaggerCategory

/-- The dagger of a `ℂ`-linear dagger category `C` is **C*-positive**: it satisfies the
positivity law of C*-categories, that for every morphism `f : X ⟶ Y` the endomorphism `f† ∘ f` of
`X` is positive, that is, equals `g† ∘ g` for some endomorphism `g` of `X`. Together with the laws
of a unitary fusion category it makes the Hermitian forms `⟨f, g⟩ 𝟙 = g† ∘ f` on the morphisms out
of a simple object positive definite.

See more: standard textbooks
Convention: only the positivity law of a C*-category (`f† ∘ f = g† ∘ g`) is asked here; that `f† ∘ f = 0` forces `f = 0`, which some sources call the positive condition, and the laws of the tensor product are those of TensorCat.IsUnitaryFusion. -/
def IsCStarPositive (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g

end TensorCat
