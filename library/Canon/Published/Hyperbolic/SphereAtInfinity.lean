/-
The sphere at infinity of the upper half-space model of hyperbolic space.
-/
import Canon.Published.Hyperbolic.HalfSpace
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The sphere at infinity of the upper half-space model

The upper half-space `Hyperbolic.HalfSpaceModel n`, of dimension `n + 1`, lies in the one-point
compactification `ℝⁿ⁺¹ ∪ {∞}`. Its boundary there is the sphere `ℝⁿ ∪ {∞}`, the sphere at infinity
of hyperbolic space: the bounding plane together with one more point. This file adds this sphere to
hyperbolic space, and says when points of hyperbolic space approach a point of it.

## Main definitions

* `Published.Hyperbolic.closedHalfSpace n`: hyperbolic space with its sphere at infinity.
* `Published.Hyperbolic.nhdsAtInfinity p`: the traces on hyperbolic space of the neighbourhoods of
  the point `p` of the sphere at infinity.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Published.Hyperbolic

/-- **Hyperbolic space with its sphere at infinity**, in the upper half-space model. The points are
those of hyperbolic space `HalfSpaceModel n`, of dimension `n + 1`, and those of the sphere at
infinity `ℝⁿ ∪ {∞}`. The topology is that of a part of the one-point compactification
`ℝⁿ⁺¹ ∪ {∞}`, where the point `a` of `ℝⁿ` is `(a, 0)`. This space is a closed ball: hyperbolic space
is its interior, and the sphere at infinity is its boundary.

See more: thurston-gt3m-notes p.20 ; purcell-hyperbolic-knot-theory p.49 -/
def closedHalfSpace (n : ℕ) : TopCat :=
  @TopCat.of (HalfSpaceModel n ⊕ OnePoint (EuclideanSpace ℝ (Fin n))) <|
    .induced (Sum.elim (fun x => ((x.1 : EuclideanSpace ℝ (Fin (n + 1))) :
      OnePoint (EuclideanSpace ℝ (Fin (n + 1))))) (OnePoint.map fun a => vector a 0)) inferInstance

/-- The filter of approach to a point `p` of the sphere at infinity `ℝⁿ ∪ {∞}` of hyperbolic space
in the upper half-space model: the traces on the upper half-space of the neighbourhoods of `p` in
hyperbolic space with its sphere at infinity. A sequence of points of hyperbolic space converges to
the point `a` of the bounding plane if its coordinates converge to `(a, 0)`, and to `∞` if the
Euclidean norm of its points tends to infinity.

See more: thurston-gt3m-notes p.20 ; purcell-hyperbolic-knot-theory p.49 ; thurston-gt3m-notes p.186
Convention: the upper half-space and its boundary carry the topology of a closed ball, so that also points of bounded height may converge to `∞`. -/
def nhdsAtInfinity {n : ℕ} (p : OnePoint (EuclideanSpace ℝ (Fin n))) : Filter (HalfSpaceModel n) :=
  comap Sum.inl (nhds (X := closedHalfSpace n) (Sum.inr p))

end Published.Hyperbolic

end
