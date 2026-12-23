/-
Flippable edges of a triangulation given by labelled triangles.
-/
import Mathlib.Data.Fin.Basic

/-!
# Flippable edges

Let triangles indexed by `F` have their sides labelled by edges in `E` through
`side : F → Fin 3 → E`, as the faces of an ideal triangulation `T` of a surface are by `T.side`. A
flip takes one edge away and puts another one in its place. This can be done at an edge between two
different triangles, which form a quadrilateral with this edge as a diagonal.

## Main definitions

* `Published2.SideLabelling.IsFlippable side e`: the edge `e` can be flipped.
-/

namespace Published2

namespace SideLabelling

variable {F E : Type*}

/-- The edge `e` is *flippable*, for a labelling `side : F → Fin 3 → E` of the sides of triangles by
edges: it is a side of two different triangles. For an ideal triangulation `T` of a surface this is
taken at `side = T.side`. The two triangles then form a quadrilateral with the diagonal `e`, and the
flip at `e` replaces it by the other diagonal.

The other edges cannot be flipped: those on the boundary, which are a side of one triangle only,
and the folded edge of a self-folded triangle, which is two sides of the same triangle.

See more: fomin-shapiro-thurston-triangulated-surfaces p.9 ; fomin-shapiro-thurston-triangulated-surfaces p.24
Convention: stated for the labelled triangles that make up the triangulation, where the source says that removing the edge leaves a quadrilateral. -/
def IsFlippable (side : F → Fin 3 → E) (e : E) : Prop :=
  ∃ f f' : F, f ≠ f' ∧ e ∈ Set.range (side f) ∧ e ∈ Set.range (side f')

end SideLabelling

end Published2
