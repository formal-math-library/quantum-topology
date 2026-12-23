/-
Determinants of coloured Burau matrices for closed braids.
-/
import Canon.Published3.Burau.Coloured
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants of closed braids

The strands of a braid carry colours, and strands that belong to one component of the closed braid
carry the same one. The multivariable Alexander polynomial of the closed braid and its Conway
potential function are read off the coloured Burau matrix of the braid.

## Main definitions

* `Published3.burauMinor c w`: the minor of the braid word `w` that gives the Alexander polynomial.
* `Published3.closedBraidPotential t w`: the potential function, with its sign and its monomial.
-/

namespace Published3

variable {n : ℕ}

/-- The **Burau minor** of a word `w` in the generators of the braid group on `n + 1` strands and
their inverses, for the colours `c` of the strands at the top: the determinant of the matrix that
remains of `1 - B` without its last row and its last column, where `B` is the coloured Burau matrix
of `w`. Let `c` be constant on the components of the closed braid. If there is only one component,
the minor is its Alexander polynomial up to a unit, and otherwise it is the multivariable Alexander
polynomial of the closed braid, up to a unit, times `1 - c n` for the colour of the last strand.

See more: standard notion (H. R. Morton, The multivariable Alexander polynomial for a closed braid)
Convention: Morton deletes a row and a column by passing to reduced matrices; defined for all colours, and of use for those that are constant on the components of the closed braid. -/
def burauMinor {R : Type*} [CommRing R] (c : Fin (n + 1) → Rˣ)
    (w : List (Fin (n + 1 - 1) × Bool)) : R :=
  ((1 - colouredBurau c w).submatrix Fin.castSucc Fin.castSucc).det

/-- The **Conway potential function of a closed braid**, computed from Burau matrices. Let `w` be a
word of length `l` in the generators of the braid group on `n + 1` strands and their inverses, and
let each strand at the top carry the variable `t k` of its component of the closed braid. The value
is the Burau minor of `w` at the colours `t k ^ (-2)`, times `t 0 ⋯ t (n - 1)`, times `(-1) ^ l` and
the determinant of the coloured Burau matrix at the colours `t k`, and divided by
`t n - (t n)⁻¹`. The sign and the determinant together are the product of the variables of the
overcrossing strands, inverted for the inverse generators.

See more: standard notion (H. R. Morton, The multivariable Alexander polynomial for a closed braid; J. Murakami, A state model for the multi-variable Alexander polynomial)
Convention: normalised so that the unknot has the potential `1 / (t - t⁻¹)` and the closure of `σ 0 ^ 2` has the potential `1`; evaluated in a field, with the value `0` by default where the last variable is `1` or `-1`. -/
def closedBraidPotential {K : Type*} [Field K] (t : Fin (n + 1) → Kˣ)
    (w : List (Fin (n + 1 - 1) × Bool)) : K :=
  burauMinor (fun k => (t k ^ 2)⁻¹) w * (∏ k : Fin n, (t k.castSucc : K)) *
    ((-1) ^ w.length * (colouredBurau t w).det) / (t (Fin.last n) - (t (Fin.last n))⁻¹)

end Published3
