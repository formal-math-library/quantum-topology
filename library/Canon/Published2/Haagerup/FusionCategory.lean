/-
Monoidal categories with the fusion rules of the Haagerup subfactor.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Simple

/-!
# Categories with Haagerup fusion rules

The even part of the Haagerup subfactor is a category with six simple objects, which are products of
an invertible object `S` of order three and a self-dual object `Y`.

## Main definitions

* `Published2.Haagerup.simples S Y`: the six simple objects.
* `Published2.Haagerup.HasFusionRules S Y`: the objects `S` and `Y` of a monoidal category obey the
  fusion rules of the even part of the Haagerup subfactor.
-/

open CategoryTheory MonoidalCategory Limits

universe v u

namespace Published2.Haagerup

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The objects `1`, `S`, `S²`, `Y`, `S Y` and `S² Y` of a monoidal category. -/
def simples (S Y : C) : List C :=
  [𝟙_ C, S, S ⊗ S, Y, S ⊗ Y, (S ⊗ S) ⊗ Y]

/-- The monoidal category `C` has the fusion rules of the even part of the Haagerup subfactor, where
`S` is the object given by the automorphism of order three and `Y` is the complement of the unit in
the object `1 ⊕ Y` given by the larger factor.

The simple objects are, up to isomorphism and without repetition, `1`, `S`, `S²`, `Y`, `S Y` and
`S² Y`. Moreover `S³` is isomorphic to `1`, `S Y` to `Y S²`, and `Y²` to `1 ⊕ Y ⊕ S Y ⊕ S² Y`.

See more: asaeda-haagerup-exotic-subfactors p.6
See more: asaeda-haagerup-exotic-subfactors p.7
See more: asaeda-haagerup-exotic-subfactors p.8 -/
def HasFusionRules [Preadditive C] [HasBinaryBiproducts C] (S Y : C) : Prop :=
  (∀ A ∈ simples S Y, Simple A) ∧ (simples S Y).Pairwise (fun A B => IsEmpty (A ≅ B)) ∧
    (∀ A : C, Simple A → ∃ B ∈ simples S Y, Nonempty (A ≅ B)) ∧
    Nonempty (S ⊗ S ⊗ S ≅ 𝟙_ C) ∧ Nonempty (S ⊗ Y ≅ Y ⊗ S ⊗ S) ∧
    Nonempty (Y ⊗ Y ≅ 𝟙_ C ⊞ Y ⊞ (S ⊗ Y) ⊞ ((S ⊗ S) ⊗ Y))

end Published2.Haagerup
