import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sets exhausted by balls

Brown proved that an increasing union of open `n`-cells is an open `n`-cell, and Stallings found
the same for piecewise-linear manifolds. Both read the hypothesis in the form that every compact
part of the set lies in a closed ball inside the set.

## Main definitions

* `Published2.BallExhaustion.IsExhaustedByBalls n U`: every compact subset of `U` lies in an
  embedded closed `n`-ball inside `U`.
-/

open Metric Set Topology

namespace Published2.BallExhaustion

/-- The subset `U` of the space `X` is **exhausted by closed `n`-balls**: for every compact subset
`K` of `U` there is a topological embedding of the closed unit ball of `ℝⁿ` in `X` whose image
contains `K` and lies in `U`.

See more: standard textbooks
Convention: the balls are embedded topologically and need not be collared; the set need not be open, and the empty set is not exhausted, since a ball is not empty. -/
def IsExhaustedByBalls {X : Type*} [TopologicalSpace X] (n : ℕ) (U : Set X) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X,
    IsEmbedding f ∧ K ⊆ range f ∧ range f ⊆ U

end Published2.BallExhaustion
