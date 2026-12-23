/-
Positive endomorphisms in a category with a dagger.
-/
import Canon.TensorCat.Unitary

/-!
# Positive endomorphisms

In a complex linear category with a dagger, such as the one of finite-dimensional Hilbert spaces,
there is a notion of positive operator.

## Main definition

* `Published3.IsPositiveEnd p`: the endomorphism `p` is positive.
-/

open CategoryTheory TensorCat DaggerCategory

namespace Published3

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] {X : C}

/-- An endomorphism `p` of an object `X` is **positive** if `p = g† ∘ g` for an endomorphism `g` of
`X`.

See more: reutter-uniqueness-unitary-structure p.5 -/
def IsPositiveEnd (p : X ⟶ X) : Prop :=
  ∃ g : X ⟶ X, p = g ≫ dagger g

end Published3
