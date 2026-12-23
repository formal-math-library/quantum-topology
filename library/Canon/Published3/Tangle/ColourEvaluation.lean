/-
The evaluation of a link diagram whose components are labelled by colours.
-/
import Canon.Published3.Tangle.Evaluation
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Link diagrams labelled by colours

A sliced diagram of a link whose components are labelled by objects of a ribbon category has a
value, an endomorphism of the unit object. The value is extended linearly to components that are
labelled by colours, formal linear combinations of objects.

## Main definitions

* `SlicedTangle.colourEvaluation θ V c T`: the value of the diagram `T` whose component `i` is
  labelled by the colour `∑ j, c i j • V j`.
-/

universe u v w w'

namespace Published3.SlicedTangle

open CategoryTheory MonoidalCategory

variable {I : Type w} {K : Type w'} [IsEmpty K] {bot top : K → List (TangleEnd I)} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]

/-- The value of a diagram without ends and coupons, when the strands with the label `i` stand for
the object `F i`: an endomorphism of the unit object. -/
def linkValue (θ : 𝟭 C ≅ 𝟭 C) (F : I → C) (T : SlicedTangle bot top [] []) : 𝟙_ C ⟶ 𝟙_ C :=
  T.evaluation θ F isEmptyElim

variable [Preadditive C] {k : Type*} [CommRing k] [Linear k C]

/-- The evaluation `⟨L(X₁, …, X_m)⟩` of a diagram `T` of a link whose components are labelled by the
colours `X i = ∑ j, c i j • V j`, formal linear combinations of objects of a ribbon category. The
components are told apart by the labels `i` of their strands. The evaluation is linear in each
colour: it is the sum, over the maps `λ` from the labels to the family `V`, of `∏ i, c i (λ i)`
times the value of the diagram whose component `i` is labelled by the object `V (λ i)`.

See more: barenz-barrett-dichromatic-state-sum p.15
See more: barenz-barrett-dichromatic-state-sum p.13
Convention: every label is carried by exactly one component, and the components of one of the source's sets have different labels with the same colour; the value is an endomorphism of the unit object. Defined for any automorphism `θ` of the identity functor, in the source the twist of the ribbon category. -/
def colourEvaluation [Fintype I] [DecidableEq I] {J : Type*} [Fintype J] (θ : 𝟭 C ≅ 𝟭 C)
    (V : J → C) (c : I → J → k) (T : SlicedTangle bot top [] []) : 𝟙_ C ⟶ 𝟙_ C :=
  ∑ col : I → J, (∏ i, c i (col i)) • T.linkValue θ fun i => V (col i)

end Published3.SlicedTangle
