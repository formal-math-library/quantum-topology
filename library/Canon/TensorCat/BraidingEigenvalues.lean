/-
The eigenvalues of the braiding of an object with itself.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Field.Defs

/-!
# Eigenvalues of a self-braiding

* `TensorCat.braidingEigenvalues k Y`: the eigenvalues of the braiding `c_{Y,Y}` on `Y ⊗ Y`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The eigenvalues of the braiding `c_{Y,Y}` on `Y ⊗ Y`: the scalars `μ` for which some non-zero
morphism into `Y ⊗ Y` becomes `μ` times itself when composed with the braiding.

See more: tuba-wenzl-braided p.16
Convention: the source speaks of eigenvalues on the simple summands of `Y ⊗ Y` in a semisimple category; morphisms into `Y ⊗ Y` say this in any linear category, and when `End (Y ⊗ Y)` is finite dimensional they give the spectrum of the braiding. -/
def braidingEigenvalues (Y : C) : Set k :=
  {μ | ∃ (W : C) (f : W ⟶ Y ⊗ Y), f ≠ 0 ∧ f ≫ (β_ Y Y).hom = μ • f}

end TensorCat
