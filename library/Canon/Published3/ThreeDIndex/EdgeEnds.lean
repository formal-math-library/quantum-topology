/-
The ends of the edges of a triangulation by glued tetrahedra.
-/
import Canon.ThreeDIndex.CuspTriangulation
import Mathlib.Data.Sym.Sym2

/-!
# The ends of the edges of a triangulation

The vertices and the edges of a triangulation by glued tetrahedra form a graph.  It may have loops,
edges both of whose ends are at one vertex, and several edges with the same ends.

## Main definition

* `Published3.edgeEnds`: the ends of an edge.
-/

namespace Published3

open TuraevViro

variable {M : Type*} [TopologicalSpace M]

/-- The **ends of an edge** of the triangulation `T`: the unordered pair of the vertices of `T` at
the two ends.  For an ideal triangulation the vertices are the cusps.  The edge which joins the
vertices `a` and `b` of a tetrahedron has as its ends the vertices of `T` that are represented by
`a` and `b`; the two are equal when the edge is a loop.

See more: ghrs-1-efficient-triangulations p.20
Convention: the source has an ideal triangulation; for other triangulations the ends are the vertices up to the gluings, whether ideal or not. -/
noncomputable def edgeEnds (T : GluedTetrahedra M) : T.Edge → Sym2 T.Cusp :=
  Quot.lift
    (fun x : T.Tet × TetEdge => (Sym2.equivMultiset T.Cusp).symm
      ⟨x.2.1.val.map (T.cuspAt x.1), (Multiset.card_map _ _).trans x.2.2⟩)
    fun x y ⟨f, hx, hs, hy, hy'⟩ => congrArg _ (Subtype.ext (by
      have key : ∀ a ∈ x.2.1.val, T.cuspAt x.1 a = T.cuspAt y.1 (T.perm f a) := fun a ha =>
        Quot.sound ⟨f, hx, fun e : a = _ => hs (e ▸ ha), by rw [hy]⟩
      simp only [hy']
      rw [Finset.image_val_of_injOn (T.perm f).injective.injOn, Multiset.map_map]
      exact Multiset.map_congr rfl key))

end Published3
