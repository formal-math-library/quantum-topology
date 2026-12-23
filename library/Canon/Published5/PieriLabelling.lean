/-
Simple objects labelled by Young diagrams that obey the Pieri rule for one box.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Simple
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# The Pieri rule for one box

The simple modules of the quantum group of `gl_n` in the tensor powers of its vector module `V` are
labelled by the Young diagrams with at most `n` rows, with the trivial module at the empty diagram,
and tensoring with `V` adds one box in all possible ways. This file states the rule for a family of
objects of any monoidal category and any set of labels.

## Main definition

* `Published5.IsPieriLabelling S V X`: the family `X`, with the label set `S`, obeys the Pieri rule
  for tensoring with `V`.
-/

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type*} [Category C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- A family `X` of objects, labelled by a set `S` of Young diagrams, **obeys the Pieri rule** for
tensoring with the object `V`: the empty diagram is a label and its object is the unit object, the
objects are simple, and the tensor product of the object of `μ` with `V` is the direct sum of the
objects of the diagrams of `S` that arise from `μ` by adding one box.

For the quantum group of `gl_n`, with its vector module `V`, the set `S` consists of the Young
diagrams with at most `n` rows. In the fusion categories of level `K` it is cut down to those whose
first and `n`-th row differ in length by at most `K`.

See more: standard textbooks
Convention: this is the rule for one box, that is for the product of a Schur polynomial with the sum of the variables; the new factor stands on the right; the direct sum is a biproduct, which is required to exist; the values of `X` outside `S` play no role. -/
structure IsPieriLabelling (S : Set YoungDiagram) (V : C) (X : YoungDiagram → C) : Prop where
  /-- The unit object has the empty diagram as its label. -/
  unit : ⊥ ∈ S ∧ Nonempty (𝟙_ C ≅ X ⊥)
  /-- The objects are simple. -/
  simple (μ : YoungDiagram) : μ ∈ S → Simple (X μ)
  /-- Tensoring with `V` adds one box in all possible ways. -/
  tensor (μ : YoungDiagram) : μ ∈ S →
    ∃ _ : HasBiproduct fun ν : {ν : YoungDiagram // ν ∈ S ∧ μ ≤ ν ∧ ν.card = μ.card + 1} => X ν,
      Nonempty (X μ ⊗ V ≅
        ⨁ fun ν : {ν : YoungDiagram // ν ∈ S ∧ μ ≤ ν ∧ ν.card = μ.card + 1} => X ν)

end Published5
