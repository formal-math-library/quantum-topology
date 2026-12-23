/-
Curves, arcs and edge weights of patterns on the triangles of a complex.
-/
import Canon.Export.Knot.NormalPattern

/-!
# Curves of arc patterns

A surface in a triangulated 3-manifold traces on the triangles a pattern of arcs, an
`Export.ArcPattern`. On the boundary of each tetrahedron the arcs of its four faces form closed
curves, the boundaries of the pieces of the surface in the tetrahedron.

## Main definitions

* `IsArc P F x y`: the points `x` and `y` are the ends of an arc in the triangle `F`.
* `curve P t x`: the curve through `x` on the boundary of the tetrahedron `t`.
* `weightedCount P w`: the number of points of the pattern, each edge having its weight.
-/

namespace Published2.NormalSurface

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The points `x` and `y` on the edges are the two **ends of an arc** of the pattern `P` in the
triangle `F`.

See more: schleimer-sphere-recognition-lies p.11
See more: lackenby-algorithms-3-manifold-theory p.11
Convention: arcs of both kinds, the normal arcs, with ends on different sides of the triangle, and the bent arcs, with both ends on one side; for a normal pattern all are normal arcs. Arcs are given by their ends and are not oriented. -/
def IsArc (P : Export.ArcPattern K) (F : Finset V) (x y : Finset V × ℤ) : Prop :=
  Export.IsRimPoint K P.points F x ∧ P.partner F x = y

open Classical in
/-- The **curve** of the pattern `P` through the point `x` on the boundary of the tetrahedron `t`,
given by its points on the edges: those that chains of arcs in the faces of `t` join to `x`. For a
normal pattern it is a normal curve.

See more: schleimer-sphere-recognition-lies p.6
Convention: for a normal pattern, a normal curve; for another one, the curve may contain bent arcs. A simple closed curve made of arcs is given by the finite set of its points on the edges; the set is empty when `x` is no point of the pattern on an edge of `t`. -/
noncomputable def curve (P : Export.ArcPattern K) (t : Finset V) (x : Finset V × ℤ) :
    Finset (Finset V × ℤ) :=
  {y ∈ P.points | y.1 ⊆ t ∧ P.OnSameCurve t x y}

/-- The **weight** of the pattern `P` with the weight `w e` for each point on the edge `e`. If `w`
is `1` on the edges of a subcomplex and `0` on the others, it is the number of points on this
subcomplex.

See more: lackenby-polynomial-reidemeister p.23
Convention: any weights in an additive commutative monoid are allowed, where the source has those of a subcomplex. -/
def weightedCount {R : Type*} [AddCommMonoid R] (P : Export.ArcPattern K) (w : Finset V → R) : R :=
  ∑ x ∈ P.points, w x.1

end Published2.NormalSurface
