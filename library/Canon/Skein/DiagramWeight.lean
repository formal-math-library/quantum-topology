/-
The weight of a link diagram on a marked surface with respect to a multicurve.
-/
import Canon.Skein.SurfaceDiagram
import Canon.Manifold.Orientation.Euclidean

/-!
# The weight of a link diagram with respect to a multicurve

Let `(F, B)` be a marked surface, `F` oriented, and let `M` be a reduced multicurve in `(F, B)`.
Przytycki and Sikora filter the skein algebra of `(F, B)` by the weight of link diagrams with
respect to `M`: the weight of a diagram `D` is the least number of points in which `D` and `M`
meet, over all the positions of the two in which they are transverse and `M` lies over `D` as
in the product `D · M`: on every interval of the boundary between marked points, the ends of
`M` come after the ends of `D` in the direction of the boundary.

## Main definitions

* `Skein.SurfaceDiagram.weight o M D`: the weight of the diagram `D` with respect to `M`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

namespace SurfaceDiagram

/-- The boundary point `q` comes later than the boundary point `p` on the boundary of the
oriented surface `F`, on one interval of the boundary without marked points: some smooth local
coordinates `e` with values in the half-plane `x₀ ≥ 0`, preserving the orientation, contain `p`
and `q` and send them to boundary points of the half-plane, the second coordinate of `q` is less
than that of `p`, and the segment of the boundary of the half-plane between the two images lies
in the image of `e` and comes from no marked point.  The half-plane has the orientation of the
plane, so that its boundary, oriented with the outward normal first, runs in the direction of
decreasing `x₁`: the later point is the lower one. -/
def weight.IsLater (o : Manifold.Orientation (𝓡∂ 2) F) (B : Set F) (q p : F) : Prop :=
  ∃ e : OpenPartialHomeomorph F (EuclideanHalfSpace 2), IsSmoothChart (𝓡∂ 2) e ∧
    (∀ x ∈ e.source, o.PreservesAt
      (Manifold.Orientation.ofModel (𝓡∂ 2) ((Manifold.Orientation.euclidean 2).toFun 0)) e x) ∧
    p ∈ e.source ∧ q ∈ e.source ∧ (e p).1 0 = 0 ∧ (e q).1 0 = 0 ∧ (e q).1 1 < (e p).1 1 ∧
    ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → z.1 1 ∈ Set.Icc ((e q).1 1) ((e p).1 1) →
      z ∈ e.target ∧ e.symm z ∉ B

/-- The link diagrams `D` and `M` are in general position: wherever they meet, each of them is
a single smooth arc and the two arcs cross transversally. -/
def weight.IsTransverse (D M : SurfaceDiagram B) : Prop :=
  ∀ p ∈ D.carrier ∩ M.carrier, IsArcAt D.carrier p ∧ IsArcAt M.carrier p ∧
    ∃ m : Filter.Germ (𝓝 p) Prop, IsCrossingAt (D.carrier ∪ M.carrier) p m

/-- The weight `w_M(D)` of the link diagram `D` on the marked surface `(F, B)` with respect to
the diagram `M`, in the source a reduced multicurve, for the orientation `o` of `F`: the least
number of common points of a diagram `D'` isotopic to `D` and a diagram `M'` isotopic to `M`,
the isotopies fixing the marked points, among the pairs in general position
(`Skein.SurfaceDiagram.weight.IsTransverse`) in which `M'` lies over `D'` as in the product
`D · M`: every end of `M'` comes later than every end of `D'` that lies on the same interval of
the boundary without marked points, in the direction of the boundary of the oriented surface
(`Skein.SurfaceDiagram.weight.IsLater`).

The weight is defined for every diagram `M`; the source takes a reduced multicurve.  If the
two diagrams have no position of this kind, the weight is `0`.

See more: przytycki-sikora-skein-algebras-surfaces p.6
See more: przytycki-sikora-skein-algebras-surfaces p.7
See more: przytycki-sikora-skein-algebras-surfaces p.6
Convention: later is meant along ∂F as the boundary of the oriented surface (F, o), outward normal first: in a chart onto the half-plane x₀ ≥ 0, the direction of decreasing x₁; M may be any diagram (in the source a reduced multicurve); the weight is 0 if D and M have no such position. -/
def weight (o : Manifold.Orientation (𝓡∂ 2) F) (M D : SurfaceDiagram B) : ℕ :=
  sInf {n : ℕ | ∃ D' M' : SurfaceDiagram B, D.IsotopicB D' ∧ M.IsotopicB M' ∧
    weight.IsTransverse D' M' ∧
    (∀ p ∈ D'.carrier, ∀ q ∈ M'.carrier, (𝓡∂ 2).IsBoundaryPoint p →
      q ∈ connectedComponentIn ((𝓡∂ 2).boundary F \ B) p → weight.IsLater o B q p) ∧
    (D'.carrier ∩ M'.carrier).encard = n}

end SurfaceDiagram

end Skein
