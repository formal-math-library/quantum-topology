import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Torsion objects

An object of a preadditive category that a power of `ℓ` kills is zero after `ℓ` is inverted.

## Main definition

* `WebsterWilliamson.IsTorsion ℓ`: the objects that a power of `ℓ` kills.
-/

open CategoryTheory

namespace WebsterWilliamson

/-- A power of `ℓ` kills the object, so it is zero after `ℓ` is inverted. -/
def IsTorsion (ℓ : ℕ) {C : Type*} [Category* C] [Preadditive C] : ObjectProperty C := fun X ↦
  ∃ n : ℕ, ℓ ^ n • 𝟙 X = 0

end WebsterWilliamson
