/-
Meridional planar surfaces in the exterior of a knot, and the graphs in which two of them meet.
-/
import Canon.Knot.Quandle
import Canon.Manifold3.BoundaryParallel
import Canon.TopManifold.Closed
import Canon.TopManifold.Submanifold

/-!
# Intersection graphs of meridional planar surfaces

One space `X` may be the exterior of two knots in two closed 3-manifolds: after surgery on the
first knot, the second is the core of the new solid torus.  A sphere that crosses one of the knots,
such as a level sphere of a height function, becomes a planar surface in `X` when the discs around
the crossings are taken away.  Two such surfaces, one for each knot, meet in arcs and circles.  On
either surface the boundary circles are the fat vertices of a graph, and the arcs are its edges.

## Main definitions

* `Published5.MeridionalSurface ν X`: a planar surface in the exterior `X` of a knot, bounded by
  meridians of the knot.
* `Published5.MeridionalSurface.Coorientation`: the choice of a positive side.
* `Published5.MeridionalSurface.sign`: the sign of a fat vertex.
* `Published5.MeridionalSurface.MeetEssentially P Q`: the surfaces `P` and `Q` are transverse, and
  each arc in which they meet is essential in both.
* `Published5.MeridionalSurface.IntersectionGraph P Q V m`: the graph on `P` made by the arcs in
  which it meets `Q`, with the vertices `V` and with `m` endpoints of edges at each vertex.
* `Published5.MeridionalSurface.IntersectionGraphs P Q V W m n`: the two graphs made by these arcs,
  one on `P` and one on `Q`.
-/

open Topology Set

namespace Published5

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A *meridional planar surface* in the exterior `X` of a knot: a connected surface that embeds in
the plane, properly embedded in `X`, whose boundary is a collection of meridians of the knot.

The knot is the core `ν (S¹ × {0})` of a tubular neighbourhood `ν (S¹ × D²)` in a closed 3-manifold,
and the circles `ν ({z} × S¹)` are its meridians.

See more: scharlemann-thin-position p.16
Convention: one surface alone, where the source takes two that are transverse and meet in essential arcs, as in `MeetEssentially`; the knot may lie in any closed 3-manifold, not only in the 3-sphere; the boundary is not empty; knot and surface are topological and locally flat, not smooth. -/
structure MeridionalSurface (ν : Circle × ℂ → M) (X : Type*) [TopologicalSpace X] where
  isClosedManifold : TopManifold.IsClosedManifold 3 M
  isOpenEmbedding : IsOpenEmbedding ν
  /-- The space `X` is the exterior of the knot. -/
  exterior : X ≃ₜ Knot.neighbourhoodExterior ν
  /-- The surface. -/
  surface : Set X
  isProperSubmanifold : TopManifold.IsProperSubmanifold 3 2 surface
  isPlanar : IsConnected surface ∧ ∃ f : surface → ℂ, IsEmbedding f
  exists_meridians : ∃ Z : Set Circle, Z.Nonempty ∧ ∀ x,
    x ∈ surface ∩ TopManifold.boundary 3 X ↔ ∃ z ∈ Z, ∃ w : Circle, (exterior x : M) = ν (z, w)

namespace MeridionalSurface

variable {X : Type*} [TopologicalSpace X] {ν : Circle × ℂ → M} {ν' : Circle × ℂ → M'}
  (P : MeridionalSurface ν X) (Q : MeridionalSurface ν' X)

/-- The point of the boundary torus over `(z, w)`: `z` runs along the knot and `w` around it. -/
noncomputable def torus (p : Circle × Circle) : X :=
  P.exterior.symm ⟨ν (p.1, p.2), fun ⟨q, hq, h⟩ => by
    rw [P.isOpenEmbedding.injective h] at hq
    exact hq.ne (Circle.norm_coe _)⟩

/-- The *punctures* of a surface: the points of the knot over which its boundary circles lie.  Each
stands for the circle over it, a fat vertex. -/
def punctures : Set Circle := {z | P.torus (z, 1) ∈ P.surface}

/-- A *coorientation* of the surface: the choice of a positive side.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: the side is given by a function that is positive on it and negative on the other side; the signs of the function near the surface alone matter, so the surface need not separate. -/
structure Coorientation where
  /-- A function that is positive on one side of the surface and negative on the other. -/
  side : X → ℝ
  side_eq_zero_iff : ∀ x, side x = 0 ↔ x ∈ P.surface
  continuousAt_side : ∀ᶠ x in 𝓝ˢ P.surface, ContinuousAt side x
  frequently_side : ∀ x ∈ P.surface, (∃ᶠ y in 𝓝 x, 0 < side y) ∧ ∃ᶠ y in 𝓝 x, side y < 0

open Classical in
/-- The *sign* of a fat vertex of a cooriented surface: `1` if the knot passes to the positive side
of the surface at this puncture, and `-1` if it passes to the negative side.  Vertices of one sign
are parallel, and vertices of different signs are antiparallel.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: the knot is run in the sense of the first coordinate of its tubular neighbourhood; the other sense changes all signs, and so does the other side of the surface. -/
noncomputable def sign (c : P.Coorientation) (z : P.punctures) : ℤˣ :=
  if ∀ᶠ s in 𝓝[>] 0, 0 < c.side (P.torus (z * Circle.exp s, 1)) then 1 else -1

/-- The component at the point `x` of the intersection of two surfaces. -/
def component (x : X) : Set X := connectedComponentIn (P.surface ∩ Q.surface) x

/-- A subset `A` of a surface, such as an arc, is *inessential* if it is parallel into the boundary
of the surface.  An inessential arc is a *trivial loop* of an intersection graph. -/
def IsInessential (A : Set X) : Prop :=
  Manifold3.IsBoundaryParallelRel (M := P.surface) {x | (x : X) ∈ TopManifold.boundary 3 X}
    {x | (x : X) ∈ A}

/-- Two surfaces are *transverse* if near each common point they are two coordinate planes of one
chart, perpendicular to the boundary. -/
def IsTransverse : Prop :=
  ∀ x ∈ P.surface ∩ Q.surface, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace 3),
    x ∈ Φ.source ∧ ∀ y ∈ Φ.source,
      (y ∈ P.surface ↔ (Φ y).1 1 = 0) ∧ (y ∈ Q.surface ↔ (Φ y).1 2 = 0)

/-- Two meridional planar surfaces, each for a knot of its own with the same exterior, *meet
essentially* if they are transverse and each arc in which they meet is essential in both surfaces,
so that neither intersection graph has a trivial loop.

See more: scharlemann-thin-position p.16
Convention: the circles in which the surfaces meet may be inessential. -/
structure MeetEssentially : Prop where
  isTransverse : IsTransverse P Q
  essential : ∀ x ∈ P.surface ∩ Q.surface ∩ TopManifold.boundary 3 X,
    ¬ P.IsInessential (component P Q x) ∧ ¬ Q.IsInessential (component P Q x)

/-- An *intersection graph* on the surface `P`, made by the arcs in which it meets the surface `Q`.
Its fat vertices are the boundary circles of `P`, and its edges are the arcs.  An edge ends where a
boundary circle of `P` meets one of `Q`, and that circle of `Q` is the label of the endpoint.  For
cooriented surfaces, both vertices and labels carry the signs of their punctures.

See more: scharlemann-thin-position p.16
See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: the endpoints at a vertex are numbered in the sense of the second coordinate of the tubular neighbourhood, which is counterclockwise at the positive vertices; two boundary circles may meet several times, and then a label has several positions. -/
structure IntersectionGraph (V : Type*) (m : ℕ) where
  isTransverse : IsTransverse P Q
  /-- The puncture at a vertex. -/
  puncture : V ≃ P.punctures
  /-- The label of the endpoints at a position, as a puncture of the other surface. -/
  label : ZMod m → Q.punctures
  /-- The place of an endpoint. -/
  endpoint : V × ZMod m → X
  range_endpoint : range endpoint = P.surface ∩ Q.surface ∩ TopManifold.boundary 3 X
  /-- The endpoints at a vertex follow one another around its boundary circle. -/
  exists_angle : ∀ v, ∃ θ : ℤ → ℝ, StrictMono θ ∧ ∀ k, θ (k + m) = θ k + 2 * Real.pi ∧
    endpoint (v, k) = P.torus (puncture v, Circle.exp (θ k))
  exists_eq_torus : ∀ v i, ∃ w, endpoint (v, i) = Q.torus (label i, w)
  /-- At each endpoint, the boundary circle at the vertex runs along the second knot in its sense,
  or at each endpoint in the other sense. -/
  exists_sense : ∃ u : ℤˣ, ∀ v i w, endpoint (v, i) = P.torus (puncture v, w) →
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ t ∈ Ico 0 Real.pi, ∃ w', P.torus (puncture v, w * Circle.exp s) =
      Q.torus (label i * Circle.exp (u * SignType.sign s * t), w')
  /-- The other end of the arc at an endpoint. -/
  partner : V × ZMod m → V × ZMod m
  partner_ne : ∀ d, partner d ≠ d
  component_inter : ∀ d, component P Q (endpoint d) ∩ TopManifold.boundary 3 X =
    {endpoint d, endpoint (partner d)}

/-- The *two intersection graphs* of a pair of surfaces, one on each surface.  They have the same
edges, the arcs in which the surfaces meet, and the vertices of either graph label the endpoints of
the other.

See more: scharlemann-thin-position p.16
See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2 -/
structure IntersectionGraphs (V W : Type*) (m n : ℕ) where
  /-- The graph on the first surface `P`. -/
  graph : P.IntersectionGraph Q V m
  /-- The graph on the second surface `Q`, with `P` in the place of the other surface. -/
  dual : Q.IntersectionGraph P W n

end MeridionalSurface

end Published5
