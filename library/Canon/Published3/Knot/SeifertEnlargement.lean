import Canon.LinearAlgebra.Matrix.SEquivalence

/-!
# The elementary enlargements of a Seifert matrix

Adding a tube to a Seifert surface of a knot adds two loops to a basis of its first homology: the
meridian of the tube and a loop that runs once along it.  The Seifert matrix grows by two rows and
two columns of a special shape.  There are two such shapes, transposed to each other, for the two
sides on which the tube can be attached.  With the unimodular congruences, which change the basis,
the two enlargements generate S-equivalence, `Matrix.IsSEquivalent`.

## Main definitions

* `Published3.columnEnlargement V ξ`: the enlargement of `V` by the column `ξ`.
* `Published3.rowEnlargement V ξ`: the enlargement of `V` by the row `ξ`.
-/

namespace Published3

open Matrix

variable {n : ℕ}

/-- The **column enlargement** of the square integer matrix `V` of size `n` by the vector `ξ`: the
matrix of size `n + 2` with the block rows `(V, ξ, 0)`, `(0, 0, 1)` and `(0, 0, 0)`, where `ξ` is
written as a column and the blocks have the sizes `n`, `1`, `1`.

Original citation: Lickorish, An Introduction to Knot Theory.
See more: standard notion (Friedl, Realizations of Seifert matrices by hyperbolic knots, arXiv:0704.3390,
Section 1; after Trotter, 1973)
Convention: the two new coordinates stand last; for every square integer matrix, also the empty one. -/
def columnEnlargement (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).reindex
    finSumFinEquiv finSumFinEquiv

/-- The **row enlargement** of the square integer matrix `V` of size `n` by the vector `ξ`: the
matrix of size `n + 2` with the block rows `(V, 0, 0)`, `(ξᵀ, 0, 0)` and `(0, 1, 0)`, where the
blocks have the sizes `n`, `1`, `1`.  It is the transpose of the column enlargement by `ξ` of the
transpose of `V`.

Original citation: Lickorish, An Introduction to Knot Theory.
See more: standard notion (Friedl, Realizations of Seifert matrices by hyperbolic knots, arXiv:0704.3390,
Section 1; after Trotter, 1973)
Convention: the two new coordinates stand last; for every square integer matrix, also the empty one. -/
def rowEnlargement (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  (columnEnlargement V.transpose ξ).transpose

end Published3
