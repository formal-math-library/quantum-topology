/-
Cutting and pasting of polygonal presentations.
-/
import Canon.Published2.PolygonPresentation

/-!
# Cutting and pasting

A surface that is made of polygons is brought to a normal form by moves.  Polygons are cut into
pieces, pieces are pasted together along their glued sides, and polygons are turned over, rotated or
renamed.

## Main definitions

* `Published2.PolygonPresentation.IsPasting P Q`: the presentation `Q` arises from `P` by pasting,
  and `P` from `Q` by cutting.
-/

open unitInterval

namespace Published2.PolygonPresentation

variable {X : Type*} [TopologicalSpace X]

/-- The polygonal presentation `Q` of the space `X` arises from the presentation `P` of `X` **by
pasting**, and `P` arises from `Q` **by cutting**: every side of a polygon of `Q` is a side of a
polygon of `P`, run through in the same or in the opposite direction.  Along their other sides the
polygons of `P` have been pasted together, and these sides lie inside the polygons of `Q`.  If there
are no others, then polygons have only been turned over, rotated or renamed.

Original citation: Lee, Introduction to Topological Manifolds.
See more: standard notion (elementary transformations of polygonal presentations; Gallier, The Classification
Theorem for Compact Surfaces And A Detour On Fractals, arXiv:0805.0562, Definition 5.2.1 (P2); Colin
de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358) -/
def IsPasting (P Q : PolygonPresentation X) : Prop :=
  ∀ s : Σ f, Fin (Q.numSides f), ∃ (r : Σ f, Fin (P.numSides f)) (b : Bool), ∀ t : I,
    Q.map (sidePoint s t) = P.map (sidePoint r (cond b t (σ t)))

end Published2.PolygonPresentation
