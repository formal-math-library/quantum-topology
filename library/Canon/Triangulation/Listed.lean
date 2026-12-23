/-
Triangulations written as finite lists of simplices.
-/
import Canon.Triangulation.Basic

/-!
# Lists of simplices

A finite simplicial complex is handed to a computer, or printed by one, as a number `n` together
with a finite list of simplices, each a list of vertex labels among `0, …, n`.  Listing the
maximal simplices suffices, the other simplices being their faces.

## Main definitions

* `TriangulationB.IsListedBy T c`: the pair `c = (n, L)` writes the complex of the triangulation
  `T`.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- The increasing map `ι` of the vertices of `T` to the labels `0, …, c.1` identifies the complex
of `T` with the one that the list `c.2` writes: every label up to `c.1` in the list is a vertex,
and the simplices are the nonempty subsets of the listed ones. -/
def IsListedVia (T : TriangulationB X) (c : ℕ × List (List ℕ))
    (ι : Fin T.numVertices → ℕ) : Prop :=
  StrictMono ι ∧ (∀ v, ι v ≤ c.1) ∧ (∀ l ∈ c.2, ∀ a ∈ l, a ≤ c.1 → ∃ v, ι v = a) ∧
    ∀ s : Finset (Fin T.numVertices),
      s ∈ T.faces ↔ s.Nonempty ∧ ∃ l ∈ c.2, s.image ι ⊆ l.toFinset

/-- The triangulation `T` is written by the number `c.1` and the list `c.2` of simplices: after
an increasing renaming of the vertices by labels among `0, …, c.1`, the simplices of `T` are the
nonempty faces of the listed ones.  The list may repeat simplices or leave out simplices that are
faces of others; it records the complex only, not the homeomorphism onto the space.

See more: lackenby-algorithms-3-manifold-theory p.3
Convention: the source leaves the encoding of a simplicial complex open; labels above `c.1` are ignored and labels in no listed simplex are no vertices, as in the realisation `Manifold3.tetrahedraSpace`. -/
def IsListedBy (T : TriangulationB X) (c : ℕ × List (List ℕ)) : Prop :=
  ∃ ι : Fin T.numVertices → ℕ, T.IsListedVia c ι

end TriangulationB
