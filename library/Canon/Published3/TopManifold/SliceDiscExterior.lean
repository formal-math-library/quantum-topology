/-
Exteriors of slice discs in 4-manifolds.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exteriors of slice discs

An open tubular neighbourhood of a slice disc `D` in a 4-manifold is the image of the open unit disc
bundle under an open embedding of `D² × ℝ²` that maps `D² × {0}` onto `D`.  What remains of the
4-manifold is an exterior of the disc.

## Main definitions

* `Published3.IsSliceDiscExterior D W`: the subset `W` of a 4-manifold is an exterior of the slice
  disc `D`.
-/

namespace Published3

variable {X : Type*} [TopologicalSpace X]

/-- The subset `W` of the 4-manifold `X` is an **exterior of the slice disc** `D`: `W = X ∖ N(D)`
for an open tubular neighbourhood `N(D)` of `D`. This neighbourhood is the image of
`D² × {v | ‖v‖ < 1}` under an open embedding `ν` of `D² × ℝ²` in `X` that maps `D² × {0}` onto `D`.

See more: fnop-foundations-four-manifolds p.124
Convention: the tubular neighbourhood is given with a trivialisation, which exists as `D` is a disc, and with a collar around it. The exterior depends on the neighbourhood, so this is a relation. Only slice discs have an exterior. -/
def IsSliceDiscExterior (D W : Set X) : Prop :=
  ∃ ν : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → X,
    Topology.IsOpenEmbedding ν ∧ ν '' {p | p.2 = 0} = D ∧ W = (ν '' {p | ‖p.2‖ < 1})ᶜ

end Published3
