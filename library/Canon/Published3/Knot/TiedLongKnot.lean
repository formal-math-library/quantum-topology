/-
Connected sum of a knot with a long knot: tying a long knot into a knot.
-/
import Canon.GaussDiagram.Formula.LongKnot
import Canon.Knot.Basic
import Canon.Manifold.Orientation.Euclidean

/-!
# Tying a long knot into a knot

To form the connected sum of a knot `K` with a long knot `J`, cut `K` open at a point and join its
loose ends to those of `J`.  In a chart about the point the knot `K` is the first coordinate axis of
`ℝ³`, and there `J` takes its place.

## Main definitions

* `Published3.LongKnot.IsTiedInto o K J M`: the knot `M` arises from the knot `K` by tying the long
  knot `J` into it.
-/

open scoped Manifold ContDiff

namespace Published3.LongKnot

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) 1 N]

/-- The knot `M` of the 3-manifold `N` with the orientation `o` is a **connected sum of the knot `K`
with the long knot `J`**, made by tying `J` into `K`: a chart `φ` of `N`, a smooth open embedding of
all of `ℝ³` that preserves orientation, meets `K` in the first coordinate axis, along which `K` runs
in the positive direction for the parameters between `a` and `b`; there `M` runs along `J` instead,
and outside the chart the two knots agree.

See more: cdm-vassiliev-book p.25 ; cdm-vassiliev-book p.34
Convention: the second summand is given as a long knot, whose two ends are joined to those of the first; the sum is read in a chart, so this is a relation between the knots themselves and not between their isotopy classes. -/
def IsTiedInto (o : Manifold.Orientation (𝓡 3) N) (K : Knot.Link (𝓡 3) N 1) (J : Knot.LongKnot)
    (M : Knot.Link (𝓡 3) N 1) : Prop :=
  ∃ (φ : EuclideanSpace ℝ (Fin 3) → N) (a b : ℝ) (u : ℝ → ℝ),
    Topology.IsOpenEmbedding φ ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ φ ∧
      (Manifold.Orientation.euclidean 3).Preserves o φ ∧
      StrictMonoOn u (Set.Ioo a b) ∧ Set.SurjOn u (Set.Ioo a b) Set.univ ∧
      (∀ t ∈ Set.Ioo a b, K 0 t = φ (Knot.LongKnot.line (u t)) ∧ M 0 t = φ (J (u t))) ∧
      ∀ t ∈ Set.Icc b (a + 2 * Real.pi), K 0 t ∉ Set.range φ ∧ M 0 t = K 0 t

end Published3.LongKnot
