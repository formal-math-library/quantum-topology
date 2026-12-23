/-
Dynnikov's triangulation of the three-sphere and the arc presentation of the link of a grid diagram.
-/
import Canon.Grid.Diagram
import Canon.Published2.SimplicialComplex.Generated
import Canon.Published3.SimplicialComplex.Join
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Arc presentations in Dynnikov's triangulation

The three-sphere is the join of two circles.  The first is the binding circle of an open book, and
each point of the second one is the centre of a page, which is a disc.  A link is in an arc
presentation when it meets each page in one open arc or not at all.  When every such arc runs
straight to the centre of its page, the link is a subcomplex of a triangulation of the sphere.

## Main definitions

* `Published2.ArcPresentation.triangulation n`: the triangulation of the three-sphere.
* `Published2.ArcPresentation.link G`: in it the arc presentation of the link of a grid diagram.
-/

namespace Published2.ArcPresentation

/-- **Dynnikov's triangulation** of the three-sphere for arc presentations with `n` arcs: the join
of the binding circle, subdivided at the `n` vertices of the link, and of the circle of the centres
of the pages, subdivided at the centres of the `n` pages with an arc.  The vertices on the binding
circle are `Sum.inl i` and the centres are `Sum.inr j`, both in their cyclic order.  So a
tetrahedron is spanned by an edge of the one circle and an edge of the other.

See more: lackenby-polynomial-reidemeister p.30
Convention: the complex triangulates the sphere for `n ≥ 3`; with fewer than three points the edges of a circle are not determined by their ends. -/
def triangulation (n : ℕ) : PreAbstractSimplicialComplex (Fin n ⊕ Fin n) :=
  Published3.join
    (SimplicialComplex.generatedBy {e | ∃ i, e = {Sum.inl i, Sum.inl (finRotate n i)}})
    (SimplicialComplex.generatedBy {e | ∃ j, e = {Sum.inr j, Sum.inr (finRotate n j)}})

/-- The **arc presentation** of the link of the grid diagram `G`, as a subcomplex of Dynnikov's
triangulation.  The columns of the diagram are the vertices of the link on the binding circle, and
its rows are the pages with an arc.  The arc in the page of row `j` joins the columns of the two
decorations of this row through the centre of the page.  So the link consists of the edges from
every column to the row of its `O` and to the row of its `X`.

See more: lackenby-polynomial-reidemeister p.30
See more: lackenby-polynomial-reidemeister p.6 -/
def link {n : ℕ} (G : Grid.Diagram n) : PreAbstractSimplicialComplex (Fin n ⊕ Fin n) :=
  SimplicialComplex.generatedBy
    {e | ∃ i, e = {Sum.inl i, Sum.inr (G.O i)} ∨ e = {Sum.inl i, Sum.inr (G.X i)}}

end Published2.ArcPresentation
