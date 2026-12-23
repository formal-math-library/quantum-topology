/-
The rule for the tensor products with the vector representation of a general linear group.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Simple
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# The Pieri rule for the vector representation

The irreducible polynomial representations of `GL_n` are labelled by the Young diagrams with at most
`n` rows, and the product with the vector representation adds a box in all possible ways.

* `IsPieriFamily n X T`: a family of objects that follows this rule.
-/

namespace Published3

open CategoryTheory MonoidalCategory Limits

/-- The Young diagram `ν` has at most `n` rows and arises from `μ` by adding one box. -/
def AddsBox (n : ℕ) (μ ν : YoungDiagram) : Prop :=
  ν.colLen 0 ≤ n ∧ μ ≤ ν ∧ ν.card = μ.card + 1

/-- The objects `T μ` of a monoidal category, one for every Young diagram `μ` with at most `n` rows,
**obey the Pieri rule** for the object `X`, as the irreducible polynomial representations of `GL_n`
do for the vector representation: the object of the empty diagram is the unit, all these objects are
simple, those of different diagrams with equally many boxes are not isomorphic, and `T μ ⊗ X` and
`X ⊗ T μ` are direct sums of the `T ν` over all diagrams `ν` with at most `n` rows that arise from
`μ` by adding one box.

Convention: diagrams with different numbers of boxes may have isomorphic objects, as for `SL_n`; the values of `T` at diagrams with more than `n` rows play no role.

See more: standard textbooks -/
structure IsPieriFamily {C : Type*} [Category C] [HasZeroMorphisms C] [MonoidalCategory C] (n : ℕ)
    (X : C) (T : YoungDiagram → C) : Prop where
  unit : Nonempty (T ⊥ ≅ 𝟙_ C)
  simple : ∀ μ, μ.colLen 0 ≤ n → Simple (T μ)
  eq_of_iso : ∀ μ ν, μ.colLen 0 ≤ n → ν.colLen 0 ≤ n → μ.card = ν.card → Nonempty (T μ ≅ T ν) →
    μ = ν
  tensor : ∀ μ, μ.colLen 0 ≤ n → ∃ _ : HasBiproduct fun ν : {ν // AddsBox n μ ν} => T ν,
    Nonempty (T μ ⊗ X ≅ ⨁ fun ν : {ν // AddsBox n μ ν} => T ν) ∧
      Nonempty (X ⊗ T μ ≅ ⨁ fun ν : {ν // AddsBox n μ ν} => T ν)

end Published3
