/-
Flips of ideal triangulations.
-/
import Canon.Surface.IdealTriangulation.Moves

/-!
# Flips of ideal triangulations

A flip removes one edge of an ideal triangulation and puts the other diagonal of the quadrilateral
around it in its place.  Any two ideal triangulations of a surface are joined by flips, and cluster
charts attached to ideal triangulations are compared along them.

## Main definition

* `Published3.IsFlip`: an ideal triangulation is a flip of another.
-/

namespace Published3

/-- The ideal triangulation `T'` is obtained from `T` by a **flip**: an edge of `T` at which two
different faces meet is replaced by the other diagonal of the quadrilateral which these two faces
form, and no other edge moves.  The inner side of a self-folded triangle, at which this triangle
meets itself, has no flip.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.90
See more: fomin-shapiro-thurston-triangulated-surfaces p.9
Convention: the edges and faces are labelled, and the new diagonal and the two new faces take over the labels of the old ones as in a diagonal exchange; `T` and `T'` may have self-folded triangles. -/
def IsFlip {S F E : Type*} [TopologicalSpace S] [DecidableEq F]
    (T T' : Surface.IdealTriangulation S F E) : Prop :=
  ∃ f₁ k₁ f₂ k₂, f₁ ≠ f₂ ∧ T.IsDiagonalExchange T' f₁ k₁ f₂ k₂

end Published3
