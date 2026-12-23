/-
Planar tangles, after V. F. R. Jones, Planar algebras I, Definition 1.7.
-/
import Canon.Skein.Planar.AnnularNetwork

/-!
# Planar tangles cut out of planar networks

The standard `k`-box `B_k` of Jones's planar algebras is a rectangle with `2 k` marked points,
`k` on its upper edge and `k` on its lower edge.  A planar `k`-tangle is the part of a planar
network that lies in this box, when the network meets the boundary of the box precisely in the
marked points, crossing it there, and the region at the corner `(0, 0)` is positively oriented.

## Main definitions

* `PlanarAlgebra.PlanarNetwork.IsPlanarTangle`: the planar `k`-tangle cut out of a planar
  network.

## See more

* V. F. R. Jones, *Planar algebras, I*.
-/

open Set

namespace PlanarAlgebra

/-- `N.IsPlanarTangle k T`: the set `T` is the planar `k`-tangle that the standard `k`-box `B_k`
cuts out of the planar network `N`.  It is the intersection of `B_k` with `N`, that is, with
the union of the curves and the boxes of `N`.  The network meets the boundary of `B_k`
precisely in the marked points of `B_k`; each of them is a point of a curve of `N` other than
an end point of an arc, and the curve passes through the boundary transversally there.  The
regions of `N` have a coherent orientation in which the region around the corner `(0, 0)` of
`B_k` is positive.

A subset of the plane is a planar `k`-tangle when it is cut out of some planar network in this
way.  For a labelled planar `k`-tangle the network is a labelled one,
`N : LabelledPlanarNetwork L`, used through its underlying network; the labels of its boxes
are the labels of the tangle.

See more: jones-planar-algebras-i p.15
See more: jones-planar-algebras-i p.15
Convention: the network is an argument, the tangle its part in the box, a subset of the plane; an orientation of the regions is the union `P` of the positive ones (`CurveSystem.IsCoherent`); marked points lie on horizontal edges, so transversal means non-horizontal velocity; labels are those of the network. -/
def PlanarNetwork.IsPlanarTangle (N : PlanarNetwork) (k : ℕ) (T : Set ℂ) : Prop :=
  T = N.carrier ∩ standardBox k ∧
    frontier (standardBox k) ∩ N.carrier = range (standardBoxMark k) ∧
    range (standardBoxMark k) ⊆ N.curves.support \ range N.curves.endpoint ∧
    (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, N.curves.curve s t ∈ range (standardBoxMark k) →
      (deriv (N.curves.curve s) t).im ≠ 0) ∧
    ∃ P, N.curves.IsCoherent (boxUnion N.size N.chart) P ∧ (0 : ℂ) ∈ P

end PlanarAlgebra
