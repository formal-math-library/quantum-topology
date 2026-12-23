import Canon.HigherCat.HomotopyPullback
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The Segal condition for two arrows

In a Segal space two composable arrows have a contractible space of composites. This is the first of
the Segal conditions, here for simplicial spaces and, level by level, for simplicial objects in
simplicial spaces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2

/-- The Segal condition for two arrows of a simplicial space `X`: the faces `{0, 1}` and `{1, 2}` of
a triangle make `X₂` the homotopy fibre product `X₁ ×_{X₀} X₁` of the pairs of composable arrows.

See more: rezk-model-homotopy-theory p.11
Convention: the case `k = 2` of the Segal maps of the source, with a homotopy fibre product, so that `X` need not be Reedy fibrant. -/
def HasComposites (X : SimplicialObject SSet.{u}) : Prop :=
  IsHomotopyPullback (X.δ (2 : Fin 3)) (X.δ (0 : Fin 3)) (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2))

/-- The Segal condition for two arrows in the first direction of a simplicial object `X` in
simplicial spaces: it holds for the simplicial space `X_{•, k}` at every level `k` of the second
direction.

See more: calaque-scheimbauer-infinity-n-cobordisms p.12 -/
def HasCompositesLevelwise (X : SimplicialObject (SimplicialObject SSet.{u})) : Prop :=
  ∀ k : SimplexCategoryᵒᵖ, HasComposites (X ⋙ (evaluation _ _).obj k)

end Published2
