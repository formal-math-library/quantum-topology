import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic

/-!
# Barycentric coordinates on the polyhedron of a simplicial complex

A point of the polyhedron of a simplicial complex `K` lies in the interior of exactly one simplex
of `K`, and is a combination of the vertices of this simplex with positive coefficients of sum one.
These are its barycentric coordinates; the coordinates with respect to all other vertices of `K`
are zero. A map of the vertices of `K` to a vector space extends over the polyhedron: a point goes
to the combination of the images of the vertices with its barycentric coordinates as coefficients.

## Main definitions

* `Published2.GeometricComplex.IsBarycentric K x t`: the family `t` consists of the barycentric
  coordinates of the point `x`.
* `Published2.GeometricComplex.barycentricCoord K v x`: the barycentric coordinate of `x` with
  respect to the vertex `v`.
* `Published2.GeometricComplex.linearExtension K f`: the extension over the polyhedron of a map `f`
  of the vertices.
-/

noncomputable section

namespace Published2.GeometricComplex

open Geometry

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The finitely supported family `t` consists of the **barycentric coordinates** of the point `x`
with respect to the simplicial complex `K`: the points with a nonzero coordinate are the vertices
of a simplex of `K`, all coordinates are nonnegative, their sum is one, and `x` is the combination
of the vertices with these coefficients. So `x` lies in the interior of that simplex.

See more: Edelsbrunner, Computational Topology course notes (Duke CPS 296.1, 2006), Section III.1
(barycentric coordinates, simplicial map); Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292; Gathmann, Algebraic Topology of Smooth Manifolds (class notes, 2026) -/
structure IsBarycentric (K : SimplicialComplex ℝ E) (x : E) (t : E →₀ ℝ) : Prop where
  /-- The points with a nonzero coordinate are the vertices of a simplex. -/
  support_mem : t.support ∈ K.faces
  /-- The coordinates are nonnegative. -/
  nonneg : ∀ v, 0 ≤ t v
  /-- The coordinates have sum one. -/
  sum_eq_one : ∑ v ∈ t.support, t v = 1
  /-- The point is the combination of the vertices with these coefficients. -/
  sum_smul_eq : ∑ v ∈ t.support, t v • v = x

open Classical in
/-- The **barycentric coordinate** of a point `x` of the polyhedron of the simplicial complex `K`
with respect to the vertex `v` of `K`: the coefficient of `v` when `x` is written as a combination,
with positive coefficients of sum one, of the vertices of the simplex that has `x` in its interior,
and zero if `v` is no vertex of this simplex.

See more: Edelsbrunner, Computational Topology course notes (Duke CPS 296.1, 2006), Section III.1
(barycentric coordinates, simplicial map); Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292; Gathmann, Algebraic Topology of Smooth Manifolds (class notes, 2026)
Convention: every point of the polyhedron has exactly one family of barycentric coordinates, so that the value zero for a point without any is never taken. -/
def barycentricCoord (K : SimplicialComplex ℝ E) (v : K.vertices) (x : K.space) : ℝ :=
  if h : ∃ t, IsBarycentric K x t then h.choose v else 0

/-- The **linear extension** over the polyhedron of the simplicial complex `K` of a map `f` from the
vertices of `K` to a real vector space: a point goes to the combination of the images of the
vertices with the barycentric coordinates of the point as coefficients.

See more: Edelsbrunner, Computational Topology course notes (Duke CPS 296.1, 2006), Section III.1
(barycentric coordinates, simplicial map); Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292; Gathmann, Algebraic Topology of Smooth Manifolds (class notes, 2026)
Convention: the vertices go to any points of a real vector space. If those of each simplex go to the vertices of a simplex of a second complex, this is the simplicial map to its polyhedron. -/
def linearExtension (K : SimplicialComplex ℝ E) (f : K.vertices → F) (x : K.space) : F :=
  ∑ᶠ v, barycentricCoord K v x • f v

end Published2.GeometricComplex
