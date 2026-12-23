import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The matrix `Q` of a quiver Hecke algebra attached to a matrix `P`

A matrix `P` of polynomials in two variables gives the matrix `Q` with entries
`Q i j (u, v) = P i j (u, v) * P j i (v, u)`, the parameter matrix of the quiver Hecke algebra
in its polynomial realization.
-/

/-- The matrix `Q` built from a matrix `P`, indexed by a set `I`, of polynomials in two
variables `u` and `v` over a commutative ring `k`: its entry `Q i j` is the product of `P i j`
and of `P j i` with its two variables exchanged, `Q i j (u, v) = P i j (u, v) * P j i (v, u)`.
The variable `u` is `X 0` and the variable `v` is `X 1`.  The source takes `P` with zero
diagonal, and then the diagonal of `Q` is zero as well; the formula is used for every `P`.

See more: rouquier-2-kac-moody p.25 -/
noncomputable def QuiverHecke.qOfP {k I : Type*} [CommRing k] (P : Matrix I I (MvPolynomial (Fin 2) k)) :
    Matrix I I (MvPolynomial (Fin 2) k) :=
  fun i j => P i j * MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (P j i)
