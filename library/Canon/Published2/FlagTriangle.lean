/-
The standard triple of flags with given vertex coordinates, and the gluing of two such triples.
-/
import Canon.Skein.Teichmuller.Higher.Snake

/-!
# Standard flag triangles and their gluing

A generic triple of flags is determined, up to projective transformations, by its vertex
coordinates, and two triples with two common flags by the edge coordinates in addition.  Here are
the standard triple with given vertex coordinates and the projective transformation that glues two
standard triples along an edge with given edge coordinates.  From these matrices a framed local
system with given coordinates is built.

## Main definitions

* `Published2.FlagTriangle.standardFrames X`: frames of the standard triple of flags.
* `Published2.FlagTriangle.crossingElement x`: the transformation across an edge.
-/

noncomputable section

namespace Published2.FlagTriangle

open HigherTeichmuller Matrix
open scoped MatrixGroups

variable {K : Type*} [Field K] {n : ℕ}

/-- The **standard triple of flags** of `K^m`, `m = n + 1`, with the vertex coordinates `X`.  It is
given by three matrices, each of which stands for the flag spanned successively by its columns:
the identity, the matrix `S` that reverses the standard basis with alternating signs, and `S M`,
where `M` is the product (9.14) of elementary matrices made from the coordinates `X`.

See more: standard notion (normal form of a generic triple of flags with given triple ratios)
See more: fock-goncharov-moduli-local-systems p.142
See more: fock-goncharov-moduli-local-systems p.144
See more: fock-goncharov-moduli-local-systems p.147
Convention: `X a b c`, with `a + b + c = m - 3`, is the vertex function of the three flags at `(a + 1, b + 1, c + 1)`; since the matrices act on vectors here, this requires that the second and the third index are exchanged in the formula. -/
def standardFrames (X : ℕ → ℕ → ℕ → Kˣ) : Fin 3 → GL (Fin (n + 1)) K :=
  ![1, antidiagonalSign, antidiagonalSign * snakeTransition fun a b c => X a c b]

/-- The **crossing element** of an edge with the edge coordinates `x₀, …, x_{m-2}`, `m = n + 1`: the
projective transformation `M S`, where `M` is the diagonal matrix with the entries
`x₀ x₁ ⋯ x_{m-2}, …, x_{m-3} x_{m-2}, x_{m-2}, 1`.  It exchanges the flags at the ends of the edge
and carries the standard triangle to the triangle on the other side of the edge.

See more: fock-goncharov-moduli-local-systems p.147
See more: fock-goncharov-moduli-local-systems p.143 -/
def crossingElement (x : Fin n → Kˣ) : ProjGenLinGroup (Fin (n + 1)) K :=
  ProjGenLinGroup.mk (edgeDiagonal x * antidiagonalSign)

end Published2.FlagTriangle
