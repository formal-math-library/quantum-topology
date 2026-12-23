/-
Edge paths of a simplicial complex.
-/
import Canon.Surface.CutSystem.TwoComplex
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.GroupTheory.PresentedGroup

/-!
# Edge paths of a simplicial complex

The edge-path groupoid of a simplicial complex is that of its two-skeleton, a two-dimensional
complex with triangular cells.  An edge path may also be written as the list of its vertices, which
is changed by elementary moves.  The edge-path group has a presentation with a generator for every
oriented edge and a relator for every triangle and for every edge of a maximal tree.

## Main definitions

* `Published2.twoSkeleton K`: the two-skeleton of the simplicial complex `K`.
* `Published2.SimplicialPath.ElementaryMove K`: the elementary moves of lists of vertices.
* `Published2.SimplicialPath.relators K T`: the relators of the edge-path group.
-/

namespace Published2

variable {V : Type*}

/-- The **two-skeleton** of a simplicial complex `K`, as a two-dimensional complex.  Two different
vertices are joined by an edge when they belong to a simplex, and a two-cell is attached along every
closed edge path with three edges whose vertices belong to a simplex.

See more: standard textbooks
See more: Friedl, Algebraic topology I - VI, Chapter 61, p. 1482, Example (3)
Convention: a simplicial complex is Mathlib's `AbstractSimplicialComplex`: its simplices are finite subsets of `V`, and every element of `V` is a vertex; a triangle is attached along all six closed edge paths round it. -/
def twoSkeleton (K : AbstractSimplicialComplex V) : Surface.TwoComplex V where
  Adj v w := v ≠ w ∧ ∃ s ∈ K, v ∈ s ∧ w ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hs => ⟨hs.1, hs.2.2, hs.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
  cells _ := {p | p.length = 3 ∧ ∃ s ∈ K, ∀ w ∈ p.support, w ∈ s}

namespace SimplicialPath

/-- An *elementary move* of edge paths in a simplicial complex `K`, written as the lists of their
vertices: a vertex is deleted that equals its neighbour in the list, or that stands between two
vertices with which it belongs to a simplex of `K`.

See more: standard textbooks
See more: Klee, The fundamental group of balanced simplicial complexes and posets, Section 3; Lackenby,
Topology and Groups
Convention: the move shortens the list; Spanier calls two edge paths simply equivalent when one of them arises from the other by such a move.  A single vertex counts as an edge path. -/
inductive ElementaryMove (K : AbstractSimplicialComplex V) : List V → List V → Prop
  /-- A repetition is deleted. -/
  | repetition (l r : List V) (v : V) : ElementaryMove K (l ++ v :: v :: r) (l ++ v :: r)
  /-- The middle vertex of a triangle is deleted. -/
  | triangle (l r : List V) {s : Finset V} (hs : s ∈ K) {u v w : V} (hu : u ∈ s) (hv : v ∈ s)
      (hw : w ∈ s) : ElementaryMove K (l ++ u :: v :: w :: r) (l ++ u :: w :: r)

/-- An *oriented edge* of a simplicial complex `K`: an ordered pair of vertices, equal or not, that
belong to a simplex of `K`.

See more: standard textbooks
See more: Klee, The fundamental group of balanced simplicial complexes and posets, Section 3; Gathmann,
Algebraic Topology of Smooth Manifolds -/
@[ext]
structure OrientedEdge (K : PreAbstractSimplicialComplex V) where
  /-- The vertex from which the edge starts. -/
  source : V
  /-- The vertex at which the edge ends. -/
  target : V
  /-- Both vertices belong to one simplex. -/
  exists_mem : ∃ s ∈ K, source ∈ s ∧ target ∈ s

/-- The relators of the presentation of the edge-path group of a connected simplicial complex `K`,
for a maximal tree `T` of its edges.  The generators are the oriented edges `(v, w)`.  The relators
are the edges of the tree, and the words `(u, v) (v, w) (u, w)⁻¹` for vertices `u`, `v`, `w` of one
simplex.

See more: standard textbooks
Original citation: Spanier, Algebraic Topology.
See more: Klee, The fundamental group of balanced simplicial complexes and posets, Section 3, Theorem
3.2 -/
def relators (K : PreAbstractSimplicialComplex V) (T : SimpleGraph V) :
    Set (FreeGroup (OrientedEdge K)) :=
  {r | (∃ e : OrientedEdge K, T.Adj e.source e.target ∧ r = .of e) ∨
    ∃ (s : Finset V) (hs : s ∈ K) (u v w : V) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s),
      r = .of ⟨u, v, s, hs, hu, hv⟩ * .of ⟨v, w, s, hs, hv, hw⟩ *
        (.of ⟨u, w, s, hs, hu, hw⟩)⁻¹}

end SimplicialPath

end Published2
