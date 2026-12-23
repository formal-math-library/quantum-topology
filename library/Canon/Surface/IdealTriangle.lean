/-
Ideal triangles among smooth oriented surfaces.
-/
import Canon.Surface.IdealTriangulation.Smooth

/-!
# The ideal triangle as a smooth oriented surface

`Surface.idealTriangle` is the closed triangle minus its three vertices, as a set of points with
barycentric coordinates.  Skein algebras need the ideal triangle as a smooth oriented surface.
This file says when a smooth oriented surface is an ideal triangle: when it is parametrised by
one triangle, none of whose sides are glued, smoothly up to the sides and with the vertices in
counterclockwise order.

## Main definitions

* `Surface.IsIdealTriangle o τ`: the smooth surface `D` with the orientation `o` is an ideal
  triangle, parametrised by `τ`, an ideal triangulation of `D` with one face whose three sides
  are three different edges.
-/

open scoped Manifold ContDiff

namespace Surface

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]

/-- The smooth surface `D` with the orientation `o` is an *ideal triangle*, parametrised by `τ`.

Here `τ` is an ideal triangulation of `D`, and three conditions are imposed.  It has exactly one
face.  No two sides lie on the same edge, so that no side of the triangle is glued to another
one and the characteristic map of the face is a homeomorphism from the closed triangle minus its
three vertices (`Surface.idealTriangle`) onto `D`.  And `τ` is smooth and compatible with the
orientation (`Surface.IdealTriangulation.IsSmooth`): this parametrisation of `D` by the triangle
is smooth up to the sides, its differential is invertible, and the vertices `0, 1, 2` follow
each other counterclockwise for `o`.

See more: le-triangular p.2
Convention: an ideal triangle is any smooth oriented surface with a parametrisation by the closed triangle minus its vertices, given as an ideal triangulation with one face and no two sides glued, in place of one fixed model; the sides are numbered counterclockwise. -/
def IsIdealTriangle (o : Manifold.Orientation I D) (τ : IdealTriangulation D F E) : Prop :=
  Nat.card F = 1 ∧ Function.Injective (fun p : F × Fin 3 => τ.side p.1 p.2) ∧ τ.IsSmooth I o

end Surface
