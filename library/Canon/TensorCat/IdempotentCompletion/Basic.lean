/-
The idempotent completion of a linear monoidal category.
-/
import Canon.TensorCat.LinearMonoidalCat
import Canon.Lemmas.CategoryTheory.KaroubiMonoidal

/-!
# The idempotent completion as a linear monoidal category

The pairs `(X, p)` of an object and an idempotent of a linear monoidal category form a linear
monoidal category, with `(X, p) ⊗ (Y, q) = (X ⊗ Y, p ⊗ q)`.

* `TensorCat.idempotentCompletion C`: the completed linear monoidal category.
* `TensorCat.idempotentCompletion.mk X p hp`: its object `(X, p)`.
-/

universe w v u

open CategoryTheory MonoidalCategory Idempotents

noncomputable section

namespace TensorCat

variable {k : Type w} [Field k]

/-- The idempotent completion of a linear monoidal category `C`.  An object is a pair `(X, p)`
of an object of `C` and an idempotent `p : X ⟶ X`; a morphism `(X, p) ⟶ (Y, q)` is a morphism
`f : X ⟶ Y` with `p ≫ f ≫ q = f`, the identity of `(X, p)` being `p`; sums and scalar multiples
are those of `C`, and the tensor product is `(X, p) ⊗ (Y, q) = (X ⊗ Y, p ⊗ q)` on objects and
that of `C` on morphisms.  The category underneath is Mathlib's `Idempotents.Karoubi C`.

See more: standard textbooks -/
def idempotentCompletion (C : LinearMonoidalCat.{w, v, u} k) :
    LinearMonoidalCat.{w, v, max u v} k where
  carrier := Karoubi C
  linear := Karoubi.linear k
  monoidalCategory := Karoubi.monoidalCategory
  monoidalPreadditiveB := Karoubi.monoidalPreadditiveB
  monoidalLinear := Karoubi.monoidalLinear k

/-- The object `(X, p)` of the idempotent completion given by an idempotent `p` of `X`. -/
def idempotentCompletion.mk {C : LinearMonoidalCat.{w, v, u} k} (X : C) (p : X ⟶ X)
    (hp : p ≫ p = p) : idempotentCompletion C :=
  (⟨X, p, hp⟩ : Karoubi C)

end TensorCat

end
