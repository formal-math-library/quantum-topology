/-
Link diagrams on a marked surface: marked diagrams as subsets, isotopy, isotopy classes.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Order.Filter.Germ.Basic

/-!
# Link diagrams on a marked surface

A surface is here a smooth manifold `F` modelled on the closed half-plane, so that it may have
a boundary; a marked surface is such an `F` together with a set `B` of marked points.

A link diagram on the marked surface is a finite collection of closed curves and of arcs
immersed in `F`, meeting only in transverse double points, the arcs ending on the boundary, with
a mark at every double point: a marked corner taken together with the opposite corner, that is,
one of the two pairs of opposite corners.  It is recorded by its image, a compact subset of `F`
which near each of its points is, in smooth local coordinates, a line, two crossing lines, or at
a boundary point a ray entering the surface, and by the marked pairs of corners.

## Main definitions

* `Skein.SurfaceDiagram B`: the type of link diagrams on the marked surface `(F, B)`.
* `Skein.SurfaceDiagram.IsotopicB`: two diagrams differ by an isotopy of `F` fixing `B`.
* `Skein.DiagramClass B`: the type of isotopy classes of link diagrams.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace SurfaceDiagram

/-- The homeomorphism `e` from an open subset of the surface `F` onto an open subset of the model
space `H'` is a system of smooth local coordinates: `e` is smooth on its source and its inverse
is smooth on its target, for the smooth structure of `H'` given by `J`. -/
def IsSmoothChart {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') (e : OpenPartialHomeomorph F H') : Prop :=
  ContMDiffOn (𝓡∂ 2) J ∞ e e.source ∧ ContMDiffOn J (𝓡∂ 2) ∞ e.symm e.target

/-- Near the point `p` the subset `K` of the surface is a smooth arc through `p`: in smooth
local coordinates with values in the plane, centred at `p`, it is the first coordinate axis. -/
def IsArcAt (K : Set F) (p : F) : Prop :=
  ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), IsSmoothChart (𝓡 2) e ∧
    p ∈ e.source ∧ e p = 0 ∧ e '' (K ∩ e.source) = {x | x 1 = 0} ∩ e.target

/-- Near the point `p` the subset `K` of the surface is a transverse crossing of two smooth arcs,
and `m` is the germ at `p` of one of the two pairs of opposite corners between them: in smooth
local coordinates with values in the plane, centred at `p`, the set `K` is the union of the two
coordinate axes and `m` is the germ of the union of the open first and third quadrants, the set
where the product of the two coordinates is positive. -/
def IsCrossingAt (K : Set F) (p : F) (m : Filter.Germ (𝓝 p) Prop) : Prop :=
  ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), IsSmoothChart (𝓡 2) e ∧
    p ∈ e.source ∧ e p = 0 ∧ e '' (K ∩ e.source) = {x | x 0 = 0 ∨ x 1 = 0} ∩ e.target ∧
    m = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop)

/-- Near the boundary point `p` the subset `K` of the surface is a smooth arc that ends at `p`
and leaves the boundary transversally: in smooth local coordinates with values in the closed
half-plane, centred at `p`, it is the ray on which the second coordinate vanishes. -/
def IsEndAt (K : Set F) (p : F) : Prop :=
  ∃ e : OpenPartialHomeomorph F (EuclideanHalfSpace 2), IsSmoothChart (𝓡∂ 2) e ∧
    p ∈ e.source ∧ e p = 0 ∧ e '' (K ∩ e.source) = {z | z.1 1 = 0} ∩ e.target

end SurfaceDiagram

/-- A link diagram (a marked diagram) on the marked surface `(F, B)`: a finite collection of
closed curves and arcs immersed in the surface `F`, with transverse double points only, the arcs
ending on the boundary of `F`, together with a mark at each double point.  One corner of the
double point is marked; this corner and the opposite one stand for the same crossing, and the
mark is recorded as the pair that they form, one of the two pairs of opposite corners.

The diagram is recorded by its image `carrier`, a compact subset of `F` which near each of its
points is a smooth arc, a transverse crossing of two smooth arcs, or the end of a smooth arc on
the boundary.  The map `mark` gives at every crossing the germ of its marked pair of corners and
at every other point of `F` the germ of the empty set.  A point of the diagram on the boundary of
`F` is not in `B`, and its boundary component contains a point of `B`.  The empty set is a
diagram; components are neither ordered nor oriented, and `F` is not oriented.

See more: przytycki-fundamentals-kbsm p.9
See more: przytycki-sikora-skein-algebras-surfaces p.5
Convention: Przytycki marks one corner at each vertex; that corner and the opposite one give the same crossing and the same two smoothings, so the mark is recorded as this pair of opposite corners. A diagram is its image, without parametrisation, smooth in local coordinates. -/
structure SurfaceDiagram [IsManifold (𝓡∂ 2) ∞ F] (B : Set F) where
  /-- The union of the curves of the diagram. -/
  carrier : Set F
  /-- The marked pair of opposite corners at each crossing, as a germ of a subset of the
  surface. -/
  mark : (p : F) → Filter.Germ (𝓝 p) Prop
  /-- The diagram is compact. -/
  isCompact_carrier : IsCompact carrier
  /-- Near each of its points the diagram is an arc, a crossing with its marked pair of corners,
  or the end of an arc on the boundary. -/
  local_model : ∀ p ∈ carrier, SurfaceDiagram.IsArcAt carrier p ∨
    SurfaceDiagram.IsCrossingAt carrier p (mark p) ∨ SurfaceDiagram.IsEndAt carrier p
  /-- Away from the crossings nothing is marked. -/
  mark_eq : ∀ p, ¬ SurfaceDiagram.IsCrossingAt carrier p (mark p) →
    mark p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)
  /-- The ends of the arcs avoid the marked points and lie on marked boundary components. -/
  end_mem : ∀ p ∈ carrier, (𝓡∂ 2).IsBoundaryPoint p →
    p ∉ B ∧ ∃ b ∈ B, b ∈ connectedComponentIn ((𝓡∂ 2).boundary F) p

namespace SurfaceDiagram

variable {B : Set F}

/-- The set of crossings of a link diagram: the points near which the diagram is a transverse
crossing of two arcs, with its marked pair of corners. -/
def crossings (D : SurfaceDiagram B) : Set F :=
  {p | IsCrossingAt D.carrier p (D.mark p)}

/-- Two link diagrams `D` and `D'` on the marked surface `(F, B)` are isotopic: an isotopy of
the surface, starting at the identity and fixing every marked point at all times, carries `D`
to `D'`.  The isotopy is given as a diffeomorphism `Φ` of `ℝ × F` which preserves the first
coordinate, the time; its time-`t` map is `p ↦ (Φ (t, p)).2`.  The time-`1` map carries the
curves of `D` onto those of `D'` and the marked corners of `D` to those of `D'`: whenever a
set represents the mark of `D'` at the image of a point `p`, its preimage represents the mark
of `D` at `p`.  The time of the isotopy runs over the whole real line and only the times `0` and
`1` are used; since the marked points are fixed, the ends of arcs slide along the boundary
without passing a marked point. -/
def IsotopicB (D D' : SurfaceDiagram B) : Prop :=
  ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
    (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧ (∀ t, ∀ b ∈ B, Φ (t, b) = (t, b)) ∧
    (fun p => (Φ (1, p)).2) '' D.carrier = D'.carrier ∧
    ∀ (p : F) (N : Set F),
      D'.mark (Φ (1, p)).2 = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 (Φ (1, p)).2) Prop) →
      D.mark p = ((fun q => (Φ (1, q)).2 ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop)

end SurfaceDiagram

/-- The set of isotopy classes of link diagrams on the marked surface `(F, B)`: the quotient of
the type of diagrams by the equivalence relation that isotopy generates. -/
def DiagramClass (B : Set F) : Type _ :=
  Quot (SurfaceDiagram.IsotopicB (B := B))

end Skein
