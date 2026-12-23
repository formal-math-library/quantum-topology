/-
Annular tangles, after V. F. R. Jones, Planar algebras I, Definition 1.11.
-/
import Canon.Skein.Planar.Tangle

/-!
# Annular tangles cut out of planar networks

The annulus `A_{j,k}` of Jones's planar algebras is a rectangle with the interior of the
standard `j`-box removed; it has `2 j` marked points on its inner boundary and `2 k` on its
outer boundary.  An annular `j`–`k` tangle is the part of a planar network that lies in this
annulus, when the network crosses the boundary of the annulus exactly at the marked points and
the regions at two corners of the boundary are positively oriented.

## Main definitions

* `PlanarAlgebra.PlanarNetwork.IsAnnularTangle`: the annular `j`–`k` tangle cut out of a planar
  network.

## See more

* V. F. R. Jones, *Planar algebras, I*.
-/

open Set

namespace PlanarAlgebra

/-- The subset of the plane covered by a planar network: its curves and its boxes. -/
def PlanarNetwork.carrier (N : PlanarNetwork) : Set ℂ :=
  N.curves.support ∪ boxUnion N.size N.chart

/-- The marked points of the annulus `A_{j,k}`: those of the standard `j`-box, on the inner
boundary, and the points `annulusOuterMark j k i`, on the outer boundary. -/
def annulusMarks (j k : ℕ) : Set ℂ :=
  range (standardBoxMark j) ∪ range (annulusOuterMark j k)

/-- `N.IsAnnularTangle j k T` says that `T` is the annular `j`–`k` tangle cut out of the planar
network `N` by the annulus `A_{j,k}`.  The set `T` is the part of `N`, boxes and curves, that
lies in the annulus.  The boundary of the annulus meets `N` at the marked points of the annulus
and nowhere else.  Every marked point lies on a curve of `N`, is not an end point of an arc,
and the curve crosses the boundary there transversally.  For some coherent orientation of the
regions of `N`, the points `(-1/2, -1/2)` and `(0, 0)`, which are corners of the outer and of
the inner boundary, lie in positively oriented regions.

The annular `j`–`k` tangles are the sets `T` for which some network `N` satisfies this.  A
labelled annular tangle is cut in the same way out of a labelled planar network
`N : LabelledPlanarNetwork L`, through its underlying network, and the labels of the boxes of
`N` are its labels.

See more: jones-planar-algebras-i p.16
See more: jones-planar-algebras-i p.17
See more: jones-planar-algebras-i p.16
Convention: the network `N` is an argument and `T` is its part in the annulus; an orientation of the regions is the union `P` of the positive ones (`CurveSystem.IsCoherent`); marked points lie on horizontal edges, so transversal means non-horizontal velocity; labels are those of `N` (`LabelledPlanarNetwork`). -/
def PlanarNetwork.IsAnnularTangle (N : PlanarNetwork) (j k : ℕ) (T : Set ℂ) : Prop :=
  T = N.carrier ∩ annulus j k ∧
    frontier (annulus j k) ∩ N.carrier = annulusMarks j k ∧
    annulusMarks j k ⊆ N.curves.support \ range N.curves.endpoint ∧
    (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, N.curves.curve s t ∈ annulusMarks j k →
      (deriv (N.curves.curve s) t).im ≠ 0) ∧
    ∃ P, N.curves.IsCoherent (boxUnion N.size N.chart) P ∧ (⟨-1/2, -1/2⟩ : ℂ) ∈ P ∧ (0 : ℂ) ∈ P

end PlanarAlgebra
