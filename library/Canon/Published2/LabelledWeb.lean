/-
Webs in labelled graphs, and faces that are adjacent across a set of edges.
-/
import Canon.Knot.LabelledGraph
import Mathlib.Data.Set.Card

/-!
# Webs and adjacent faces

A labelled graph on a surface has signed vertices, and every vertex has one endpoint of an edge for
each label. A web is a part of the graph with vertices of one sign that few edges leave. The faces
of the graph are the vertices of the dual graph, in which every edge joins the faces on its two
sides.

* `Published2.LabelledWeb.IsWeb Γ L`: the vertices in `L` span a web.
* `Published2.LabelledWeb.AreAdjacentAcross Γ face B a b`: an edge of the set `B` has the faces `a`
  and `b` on its two sides.
-/

open Knot

namespace Published2.LabelledWeb

variable {V F : Type*} {m : ℕ}

/-- The vertices in `L` span a *web* of the labelled graph `Γ`: there is one at least, all have the
same sign, and the number of endpoints at them whose edge leads out of `L` is less than the number
`m` of labels.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: a web is given by its vertices and has all edges of the graph between them; it need not be connected. -/
structure IsWeb (Γ : LabelledGraph V m) (L : Set V) : Prop where
  /-- A web has a vertex. -/
  nonempty : L.Nonempty
  /-- Its vertices have one sign. -/
  vertexSign_eq : ∀ v ∈ L, ∀ w ∈ L, Γ.vertexSign v = Γ.vertexSign w
  /-- Fewer edges leave it than there are labels. -/
  encard_lt : {d : V × ZMod m | d.1 ∈ L ∧ (Γ.partner d).1 ∉ L}.encard < m

/-- The faces `a` and `b` are *adjacent across* the set `B` of edges: some edge in `B` has one of
them on each side. In the dual graph, whose vertices are the faces, they are joined by an edge that
belongs to `B`.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Wikipedia, Dual graph
Convention: a set of edges is given by endpoints, and an edge belongs to it if one of its ends does; a face is adjacent to itself if it lies on both sides of an edge. -/
def AreAdjacentAcross (Γ : LabelledGraph V m) (face : V × ZMod m → F) (B : Set (V × ZMod m))
    (a b : F) : Prop :=
  Γ.Crosses face B a b ∨ Γ.Crosses face B b a

end Published2.LabelledWeb
