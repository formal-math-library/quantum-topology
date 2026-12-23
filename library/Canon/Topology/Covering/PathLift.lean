/-
Lifts of paths through a map of topological spaces.
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-- A lift of a path through a map: for a map `p : E → X` of topological spaces and a path `ω`
in `X`, the path `ω'` in `E` is a lift of `ω` through `p` when `p ∘ ω' = ω`, that is, when
`p (ω' s) = ω s` for every point `s` of the unit interval.  Paths are continuous maps out of the
unit interval.  Nothing is asked of `p` here; the source takes `p` to be a covering map.

See more: standard textbooks -/
def IsPathLift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X)
    (ω : C(unitInterval, X)) (ω' : C(unitInterval, E)) : Prop :=
  ∀ s : unitInterval, p (ω' s) = ω s
