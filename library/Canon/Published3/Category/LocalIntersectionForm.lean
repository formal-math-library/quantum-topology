/-
The local intersection form of an object of a linear category.
-/
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The local intersection form

How often an indecomposable object `B` occurs as a direct summand of an object `X` is decided by the
pairing that composes a map from `B` to `X` with a map back: the number of these summands is the
rank of the pairing, which is the dimension of the space of maps from `B` to `X` modulo the kernel.

## Main definition

* `Published3.localIntersectionForm k B X`: the pairing.
-/

namespace Published3

open CategoryTheory

/-- The **local intersection form** of the object `X` at the object `B`, in a category that is
linear over `k`.  It pairs a map `f : B ⟶ X` with a map `g : X ⟶ B` to their composite, which is an
endomorphism of `B`.

See more: elias-williamson-hodge-soergel p.7
Convention: in the source `B` is an indecomposable bimodule with no endomorphisms but the scalars, so that the values are numbers, and `X` is the product of two others; adjoints identify the two spaces of maps there. -/
def localIntersectionForm (k : Type*) [CommRing k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] (B X : C) : (B ⟶ X) →ₗ[k] (X ⟶ B) →ₗ[k] (B ⟶ B) :=
  Linear.comp B X B

end Published3
