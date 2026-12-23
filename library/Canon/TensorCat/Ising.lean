/-
The Ising fusion rules: three simple objects `1`, `δ`, `X` with `X ⊗ X ≅ 1 ⊕ δ`.
-/
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Simple

/-!
# The Ising fusion rules

A monoidal category has the Ising fusion rules when it has exactly three simple objects up to
isomorphism: the unit `𝟙`, an invertible object `δ` and a third object `X` whose tensor square
is `𝟙 ⊕ δ`.

* `TensorCat.IsIsing C`: the category `C` has the Ising fusion rules.  It is stated for a
  monoidal category with zero morphisms, the structure needed to speak of simple objects.

Ising categories themselves are `CategoryTheory.IsIsingFusion`, the fusion categories of
Frobenius–Perron dimension `4` that are not pointed.  Over an algebraically closed field a fusion
category is one exactly when it has the Ising fusion rules
(`TensorCat.isIsing_iff_FPdimCat_eq_four`); the rules are what the lemmas and the tests about
Ising categories work with.
-/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]

/-- A monoidal category has the Ising fusion rules when its unit object is simple and there
are two further simple objects `δ` and `X`, with `δ` not isomorphic to the unit, such that
every simple object is isomorphic to the unit, to `δ` or to `X`, and
`δ ⊗ δ ≅ 𝟙`, `δ ⊗ X ≅ X`, `X ⊗ δ ≅ X`, `X ⊗ X ≅ 𝟙 ⊕ δ`.
The direct sum `𝟙 ⊕ δ` is given by a binary bicone that is a biproduct. -/
def IsIsing : Prop :=
  Simple (𝟙_ C) ∧ ∃ δ X : C, Simple δ ∧ Simple X ∧ IsEmpty (δ ≅ 𝟙_ C) ∧
    (∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ δ) ∨ Nonempty (Y ≅ X)) ∧
    Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧ Nonempty (δ ⊗ X ≅ X) ∧ Nonempty (X ⊗ δ ≅ X) ∧
    ∃ b : BinaryBicone (𝟙_ C) δ, Nonempty b.IsBilimit ∧ Nonempty (X ⊗ X ≅ b.pt)

end TensorCat
