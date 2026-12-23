/-
Flips of triangulations given by labelled triangles.
-/
import Canon.Published2.SideLabelling.Isomorphism
import Canon.Surface.IdealTriangulation.Flip

/-!
# Flips

Let triangles indexed by `F` have their sides labelled by edges in `E` through
`side : F → Fin 3 → E`, counterclockwise, as the faces of an ideal triangulation `T` of an oriented
surface are by `T.side`.  A flip takes an edge away and puts another one in its place.

## Main definitions

* `Published2.SideLabelling.IsFlip side side' σ e`: the triangulation `side'` is obtained from the
  triangulation `side` by the flip of the edge `e`.
-/

namespace Published2

namespace SideLabelling

variable {F E F' E' : Type*}

open Classical in
/-- The triangulation `side'` is obtained from the triangulation `side` by the **flip** of the edge
`e`.  The edge `e` is a side of two different triangles `f` and `g`.  Together they form a
quadrilateral with `e` as a diagonal, and in the new triangulation the other diagonal takes the
place of `e`.  The bijection `σ` says how the edges are called there: it sends `e` to the new
diagonal and each other edge to itself.

See more: fomin-shapiro-thurston-triangulated-surfaces p.9
See more: fomin-shapiro-thurston-triangulated-surfaces p.10
Convention: stated for the labelled triangles that make up a triangulation, so up to homeomorphisms of the surface; the triangles may be numbered in another way afterwards. -/
def IsFlip (side : F → Fin 3 → E) (side' : F' → Fin 3 → E') (σ : E ≃ E') (e : E) : Prop :=
  ∃ f i g j, f ≠ g ∧ side f i = e ∧ side g j = e ∧
    IsIsomorphism (Surface.flipSide side f i g j) side' σ

end SideLabelling

end Published2
