/-
The word that writes a triangulation.
-/
import Canon.Triangulation.Basic
import Canon.Complexity.Encoding
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex

/-!
# Triangulations as words

An algorithm that constructs a triangulation writes it as a word over a finite alphabet.  The
triangulations of this library are finite simplicial complexes with vertices `0, …, n - 1`
together with a homeomorphism from the realisation; only the complex is written down.  The word
lists the number of vertices and then every face, over Mathlib's machine alphabet
`Computability.Γ'`, as binary numerals separated by commas (`Complexity.natListCode`).

## Main definitions

* `TriangulationB.code T`: the word of the triangulation `T`.

The word determines the number of vertices and the complex; see
`Canon/Triangulation/Code/Sanity.lean`.
-/

open Computability

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- The list of the face lists of a family `F` of sets of vertices among `0, …, n - 1`: every
member of `F` is written as the increasing list of its vertices, and these lists are arranged in
lexicographic order. -/
noncomputable def faceLists {n : ℕ} (F : Set (Finset (Fin n))) : List (List ℕ) :=
  ((Set.toFinite F).toFinset.image fun s : Finset (Fin n) => s.sort.map Fin.val).sort

/-- The list of numbers that records a triangulation: the number of vertices; then for each
simplex, in the order of `TriangulationB.faceLists`, the number of its vertices followed by its
vertices in increasing order. -/
noncomputable def codeList (T : TriangulationB X) : List ℕ :=
  T.numVertices :: (faceLists T.faces).flatMap fun l => l.length :: l

/-- The word that writes a triangulation as the output of a computation: the binary numerals,
each followed by a comma, of the number of vertices and then, for every face of the complex, of
the number of its vertices and of these vertices in increasing order.  The faces follow each other
in the lexicographic order of their increasing vertex lists.  The word records the simplicial
complex only, not the homeomorphism onto the space; it determines the number of vertices and the
complex.

See more: lackenby-algorithms-3-manifold-theory p.3
Convention: every face is listed, not only the tetrahedra, so that the word determines the complex; numerals are binary as in `Complexity.natListCode`. -/
noncomputable def code (T : TriangulationB X) : List Γ' :=
  Complexity.natListCode T.codeList

end TriangulationB
