/-
Symbols of surfaces whose polygons have all their vertices glued to one point.
-/
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Relation

/-!
# Surface symbols with one vertex

Polygons whose sides carry signed letters are glued along the sides with equal letters, in the
direction of the letters.  The gluing identifies some of their vertices with each other.

The word `w i` is read along the boundary of the `i`-th polygon.  Its letters number the sides of
the polygon, and a vertex of the polygon has the number of the side that begins there.

## Main definitions

* `Published2.SurfaceSymbol.HasOneVertex w`: all the vertices are glued to one point.
-/

namespace Published2.SurfaceSymbol

/-- The symbol `w` of a surface, the family of the boundary words of its polygons, has *one
vertex*: when the sides with equal letters are glued in the direction of the letter, all the
vertices of all the polygons are identified to a single point.

The vertex `next s` follows the vertex `s` on its polygon.  The letter of the side `s`, which runs
from `s` to `next s`, begins at the vertex `first s` and ends at the vertex `last s`: if its sign is
`true` it runs in the direction of the boundary, otherwise against it.  Gluing two sides with the
same letter identifies their first vertices and their last vertices.  The condition is that one
vertex is equivalent to every vertex under the equivalence relation that this generates.

Original citation: Massey, Algebraic Topology.
See more: Gallier, The Classification Theorem for Compact Surfaces and a Detour on Fractals,
arXiv:0805.0562, §5.1 (vertices as classes of edge ends); §5.2 (single vertex); Lentner, Mierach,
Schweigert, Sommerhäuser, Hochschild Cohomology, Modular Tensor Categories, and Mapping Class Groups
I, arXiv:2003.06527
Convention: several polygons are allowed where the source has one, and a letter may stand on any number of sides; a symbol without sides has no vertex. -/
def HasOneVertex {ι α : Type*} (w : ι → List (α × Bool)) : Prop :=
  let next (s : Σ i, Fin (w i).length) : Σ i, Fin (w i).length := ⟨s.1, finRotate _ s.2⟩
  let first s := if ((w s.1).get s.2).2 then s else next s
  let last s := if ((w s.1).get s.2).2 then next s else s
  ∃ v, ∀ u, Relation.EqvGen (fun p q => ∃ s t, ((w s.1).get s.2).1 = ((w t.1).get t.2).1 ∧
    (p = first s ∧ q = first t ∨ p = last s ∧ q = last t)) v u

end Published2.SurfaceSymbol
