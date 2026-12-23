import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The boundary and the interior simplices of a pseudomanifold

A pseudomanifold of dimension `n` with boundary is a simplicial complex all of whose maximal
simplices have dimension `n` and in which a simplex of dimension `n - 1` is a face of at most two
simplices of dimension `n`. Those that are a face of only one span the boundary. For `n = 2` and
`n = 3` this gives the boundary of a triangulated surface and of a triangulated three-manifold.

## Main definitions

* `Published2.Pseudomanifold.boundary K n`: the boundary, a subcomplex.
* `Published2.Pseudomanifold.interiorSimplices K n`: the interior simplices, those outside the
  boundary.
-/

namespace Published2.Pseudomanifold

variable {V : Type*}

/-- The **boundary** `∂K` of a pure simplicial complex `K` of dimension `n`, such as a
pseudomanifold with boundary or a triangulated manifold: the subcomplex spanned by the
`(n - 1)`-simplices of `K` that are a face of exactly one `n`-simplex of `K`. Its simplices are
the nonempty faces of these `(n - 1)`-simplices.

Convention: a simplex is its finite set of vertices, so an `n`-simplex has `n + 1` elements, and the boundary is empty for `n = 0`; the same rule is used for a complex that is not pure of dimension `n`.

See more: standard textbooks -/
def boundary (K : PreAbstractSimplicialComplex V) (n : ℕ) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ t ∈ K, s ⊆ t ∧ t.card = n ∧ ∃! u, u ∈ K ∧ t ⊆ u ∧ u.card = n + 1}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hrs hr =>
    ⟨hr, hs.2.imp fun _ ht => ⟨ht.1, hrs.trans ht.2.1, ht.2.2⟩⟩⟩

/-- The **interior simplices** of a pure simplicial complex `K` of dimension `n`, such as a
triangulated manifold: the simplices of `K` that do not lie in its boundary. For a triangulated
surface, `n = 2`, the interior vertices are the vertices that lie on no boundary edge, and the
interior edges are the edges that are no boundary edges.

See more: standard textbooks -/
def interiorSimplices (K : PreAbstractSimplicialComplex V) (n : ℕ) : Set (Finset V) :=
  {s | s ∈ K ∧ s ∉ boundary K n}

end Published2.Pseudomanifold
