/-
The triangulation of a product of simplicial complexes.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Order.Preorder.Chain

/-!
# The product of two simplicial complexes

The product of two simplices is not a simplex, but when the vertices of both are ordered there is a
standard way to cut it into simplices without new vertices.  The vertices of the product are the
points of a grid, and its simplices are the monotone staircases in the grid and their parts.  A
square is cut by a diagonal into two triangles, and a prism over a triangle into three tetrahedra.

## Main definitions

* `Published2.productTriangulation K L`: the triangulation of the product of two complexes.
-/

namespace Published2

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The **staircase triangulation** of the product of two simplicial complexes `K` and `L` with
ordered vertices.  Its vertices are the pairs of a vertex of `K` and a vertex of `L`.  A nonempty
finite set of pairs is a simplex when its members can be listed as `(a₀, b₀), …, (aₙ, bₙ)` with
`a₀ ≤ ⋯ ≤ aₙ` and `b₀ ≤ ⋯ ≤ bₙ`, the entries `aᵢ` are the vertices of a simplex of `K`, and the
entries `bᵢ` are the vertices of a simplex of `L`.

Original citation: Eilenberg, Steenrod, Foundations of Algebraic Topology.
See more: Friedl, Algebraic topology I - VI, Section 61.5, Definition; Joswig–Witte, Products of
foldable triangulations, arXiv:math/0508180; Druţu–Kapovich, Geometric Group Theory
Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.515.
See more: Joswig–Witte, Products of foldable triangulations, arXiv:math/0508180, §3.1; Druţu–Kapovich,
Geometric Group Theory
Convention: all vertices of a complex are ordered, although only the order in each simplex matters. -/
def productTriangulation (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    PreAbstractSimplicialComplex (α × β) where
  faces := {s | IsChain (· ≤ ·) (s : Set (α × β)) ∧ s.image Prod.fst ∈ K ∧ s.image Prod.snd ∈ L}
  isRelLowerSet_faces := fun _ ⟨h1, h2, h3⟩ =>
    ⟨Finset.image_nonempty.1 (K.isRelLowerSet_faces h2).1, fun _ hts ht =>
      ⟨h1.mono (Finset.coe_subset.2 hts),
        (K.isRelLowerSet_faces h2).2 (Finset.image_subset_image hts) (ht.image _),
        (L.isRelLowerSet_faces h3).2 (Finset.image_subset_image hts) (ht.image _)⟩⟩

end Published2
