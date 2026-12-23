/-
Oriented bordisms that are pieces of a given oriented manifold.
-/
import Canon.Bordism.Domain

/-!
# Pieces of an oriented manifold

Cutting an oriented manifold `X` along closed hypersurfaces, for instance an oriented bordism along
regular levels of a Morse function, gives pieces: compact parts of `X` of the same dimension with
smooth boundary, and with the orientation of `X`.  If the boundary of a piece is divided into an
incoming part `A` and an outgoing part `B`, with the orientations that these have in a bordism, the
piece is an oriented bordism from `A` to `B` inside `X`.

## Main definition

* `Published2.Bordism.OrientedPiece o A B`: the pieces from `A` to `B` of the manifold oriented by
  `o`.
-/

namespace Published2.Bordism

open BordismB
open scoped Manifold ContDiff

/-- A **piece** of an oriented manifold `X` from the closed oriented manifold `A` to `B`: an
oriented bordism from `A` to `B`, with collars of its two ends, and an embedding `incl` of it in
`X`, of codimension zero, which preserves orientation.  For the orientation `o` of an oriented
bordism `W` this is a bordism inside the bordism `W`.

Original citation: Milnor, Lectures on the h-cobordism theorem.
See more: standard notion (an oriented cobordism as in Freed, Bordism: Old and New, Definition 1.19 and Lecture
2, 'Oriented bordism', that is a submanifold of codimension zero of a given manifold; Shulman,
Framed bicategories and monoidal fibrations, arXiv:0706.1286, Example 2.7)
Convention: the manifold may have a boundary, which the two ends may touch; the piece is an abstract bordism with an embedding, so its set of points in the manifold is the range of the embedding. -/
structure OrientedPiece {m : ℕ} {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] (o : Manifold.Orientation I X) (A B : ClosedOrientedManifold m) extends
    BordismB A B where
  /-- The embedding of the bordism in the manifold. -/
  incl : carrier → X
  isDomain_incl : IsDomain o toBordismB incl

end Published2.Bordism
