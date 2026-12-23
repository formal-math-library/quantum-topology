/-
Closed manifolds as bordisms between empty bordisms.
-/
import Canon.Bordism.TwoBordism

/-!
# Closed manifolds as bordisms between empty bordisms

A closed oriented manifold of dimension `m + 2` is a 2-morphism of the oriented bordism bicategory,
from the empty bordism to the empty bordism.

## Main definition

* `Published3.IsClosedTwoBordism W o`: the 2-morphism `W` is a closed manifold with the orientation
  `o`.
-/

open scoped Manifold ContDiff

namespace Published3

open BordismB

/-- The bordism `W` between the bordisms `S` and `T` of dimension `m + 1` is the **closed oriented
manifold** `X` of dimension `m + 2`: there are no points in `S` and `T`, and a diffeomorphism from
`W` to `X` preserves orientation.

See more: freed-cobordism-hypothesis p.22
Convention: the case of surfaces is `m = 0`; all bordisms are oriented; `S` and `T` are two copies of the empty bordism, so that `W` has no boundary and `X` is closed. -/
def IsClosedTwoBordism {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (W : TwoBordism S T) {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] (o : Manifold.Orientation I X) : Prop :=
  IsEmpty S.carrier ∧ IsEmpty T.carrier ∧
    ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), I⟯ X, W.orientation.Preserves o ψ

end Published3
