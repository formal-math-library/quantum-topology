/-
Simple polyhedra in the piecewise linear category, with and without boundary.
-/
import Canon.Topology.PiecewiseLinear.PointKind

/-!
# Simple polyhedra in the piecewise linear category

A simple polyhedron is a compact 2-dimensional polyhedron that is, near each of its points, a PL
copy of a disc, of three half discs along an interval, or of the cone on the edges of a
tetrahedron; a simple polyhedron with boundary may also look like a half disc or like the end of
a triple line.

## Main definitions

* `Geometry.SimplicialComplex.IsPLSimplePolyhedron`: simple polyhedra, boundary allowed.
* `Geometry.SimplicialComplex.IsClosedPLSimplePolyhedron`: those without boundary.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A simple polyhedron, boundary allowed: a nonempty compact polyhedron in which every point has
a closed neighbourhood PL homeomorphic, with the point going to `0`, to one of five models: a
disc, a product of the cone over three points with `[-1, 1]`, the cone on the edges of a
tetrahedron, a half disc, and a product of the cone over three points with `[0, 1]`.

Convention: the closed neighbourhood is the image of a PL embedding of the compact model, which is then a PL homeomorphism onto it; the polyhedron is nonempty, being 2-dimensional.

See more: standard textbooks -/
def IsPLSimplePolyhedron (X : Set E) : Prop :=
  X.Nonempty ∧ IsCompactPolyhedron X ∧ ∀ x ∈ X,
    IsPLPointOfKind X SpineModel.disc x ∨ IsPLPointOfKind X SpineModel.tripleLine x ∨
      IsPLPointOfKind X SpineModel.vertexCone x ∨ IsPLPointOfKind X SpineModel.halfDisc x ∨
        IsPLPointOfKind X SpineModel.tripleLineEnd x

/-- A simple polyhedron without boundary: a nonempty compact polyhedron in which every point has
a neighbourhood PL homeomorphic, with the point going to `0`, to a disc, to a product of an
interval with the cone over three points, or to the cone on the edges of a tetrahedron.

Convention: "link a circle, a circle with a diameter, or K₄" is read as the cones on these, the three models, in the PL sense; the polyhedron is nonempty, being 2-dimensional.

See more: cmmn-complexity-non-orientable p.3 -/
def IsClosedPLSimplePolyhedron (X : Set E) : Prop :=
  X.Nonempty ∧ IsCompactPolyhedron X ∧ ∀ x ∈ X,
    IsPLPointOfKind X SpineModel.disc x ∨ IsPLPointOfKind X SpineModel.tripleLine x ∨
      IsPLPointOfKind X SpineModel.vertexCone x

end Geometry.SimplicialComplex
