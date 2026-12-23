import Canon.Skein.GeneralizedMarkedSurfaceBoundaryArc
import Canon.Skein.GeneralizedMarkedSurfaceEssentialPLink

/-!
# Arcs in a bordered surface with marked points

Let `(S, M)` be a bordered surface with marked points: a surface `S` with boundary and a finite
set `M` of marked points of `S`. An arc in `(S, M)` is a curve which joins two marked points,
possibly one and the same, is simple apart from that, stays away from `M` and from the boundary
of `S` between its two ends, and bounds neither a monogon nor a digon free of punctures: it can
be contracted neither into a marked point nor onto the boundary. Arcs are taken up to isotopy
among such curves.

## Main definition

* `Skein.PointedSurface.IsEssentialArc S γ`: the map `γ : [0, 1] → S` is an arc in the
  bordered surface with marked points `S`.
-/

open scoped Manifold ContDiff

namespace Skein.PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- An **arc** in the bordered surface with marked points `(S, M)`, also called an essential
arc: a curve `γ : [0, 1] → S` with the following four properties.

* Both ends `γ 0` and `γ 1` are points of `M`.
* The curve is simple; the one coincidence allowed is `γ 0 = γ 1`.
* Between its two ends the curve meets neither `M` nor the boundary `∂S`.
* No monogon and no digon without punctures is cut out by `γ`; put differently, `γ` can be
  contracted neither into a marked point nor onto `∂S`.

The first two properties and the first half of the third say that `γ` is a `P`-arc for `P = M`.
A monogon without punctures is cut out when `γ` is the boundary of a disc with no marked point
in its interior, so that `γ` contracts into its end: this is excluded by asking for an essential
`P`-link. A digon without punctures, with a piece of `∂S` as its second side, is cut out when
`γ` can be moved onto the boundary through `P`-arcs: this is excluded by asking that `γ` is not a
boundary arc. Arcs are taken up to isotopy among the curves with these four properties.

See more: fomin-shapiro-thurston-triangulated-surfaces p.6
See more: hatcher-1991-triangulations p.1
See more: fomin-shapiro-thurston-triangulated-surfaces p.6
See more: hatcher-1991-triangulations p.1
Convention: the pair `(S, M)` is a `Skein.PointedSurface`, which need not be compact or connected and is not asked to satisfy the source's conditions on the number of marked points; a curve is a smooth immersion of the interval. -/
def IsEssentialArc (S : PointedSurface F) (γ : Set.Icc (0 : ℝ) 1 → F) : Prop :=
  S.IsEssentialPLink (𝓡∂ 1) γ ∧
    (∀ t ∈ (𝓡∂ 1).interior (Set.Icc (0 : ℝ) 1), γ t ∉ (𝓡∂ 2).boundary F) ∧
    ¬ S.IsBoundaryArc γ

end Skein.PointedSurface
