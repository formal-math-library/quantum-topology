/-
The marked diagram of a link in an interval bundle over a surface.
-/
import Canon.Diagram.Marked
import Canon.Knot.Basic
import Canon.Published3.Knot.IntervalBundle

/-!
# The marked diagram of a link

The projection of a link in an oriented interval bundle over a surface is a system of closed curves
on the surface.  If it is in general position, the link has a marked diagram on the surface: the
marked corner at a double point says how the two branches of the link lie over each other.

## Main definition

* `Published3.IsMarkedProjection D o p K`: the marked diagram `D` is the projection of the link `K`.
-/

open scoped Manifold ContDiff

namespace Published3

open Diagram

/-- The marked diagram `D` on the surface `F` is the **projection of the link** `K` in an oriented
interval bundle over `F` with the projection `p`.  The components of the link project to the curves
of `D`.  At a vertex, the two branches of the link form a positive crossing when each of them leaves
the vertex along the half-branch that bounds the marked corner.

See more: standard notion (a diagram of an unframed link in an interval bundle over a surface)
See more: przytycki-fundamentals-kbsm p.9
See more: przytycki-fundamentals-kbsm p.11
Convention: a corner and the opposite one stand for the same crossing, so the diagram is not unique if it has a vertex; the link is not framed, and it lies in the interior of the bundle near the vertices. -/
structure IsMarkedProjection {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H' F] {n : ℕ} (D : MarkedDiagram J F n) (o : Manifold.Orientation I N) (p : N → F)
    (K : Knot.Link I N n) : Prop where
  /-- The map `p` is the projection of an interval bundle. -/
  nonempty_intervalBundle : Nonempty (IntervalBundle o J p)
  /-- The link projects to the curves of the diagram. -/
  proj_eq : ∀ i s, p (K i s) = D i s
  /-- At the vertices, the branches of the link lie over each other as the marked corners say. -/
  isPositiveCrossing : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
    IsPositiveCrossing o J p (fun u => K i (s + D.aheadSign i s * u))
      (fun u => K j (t + D.aheadSign j t * u)) 0 0

end Published3
