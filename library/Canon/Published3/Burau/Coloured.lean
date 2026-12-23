/-
The coloured Burau matrix of a braid word.
-/
import Canon.Braid.Perm
import Canon.Lemmas.Burau.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The coloured Burau matrix

A braid is drawn downwards from its first letter, and each of its strands carries a colour, a unit
of a commutative ring `R`. The Burau matrix of the braid has a version with one variable for each
colour: at each crossing the two colours that meet there take the place of the variable `t`.

## Main definitions

* `Published3.colouredBurau c w`: the coloured Burau matrix of the braid word `w`, for the colours
  `c` of the strands at the top.

The generic case is that of independent variables, where `R` is the ring of Laurent polynomials in
the colours of the components of the closed braid. For a pure braid it gives the matrix of Gassner's
representation.
-/

namespace Published3

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The two-by-two block of a crossing at which the strand from the upper left has the colour `s`
and the strand from the upper right the colour `t`. For a generator (`true`) it has the rows
`(1 - s, t)` and `(1, 0)`, for the inverse of a generator (`false`) the rows `(0, 1)` and
`(s⁻¹, s⁻¹ (t - 1))`. -/
def colouredBurauBlock (s t : Rˣ) : Bool → Matrix (Fin 2) (Fin 2) R
  | true => !![1 - (s : R), (t : R); 1, 0]
  | false => !![0, 1; ((s⁻¹ : Rˣ) : R), ((s⁻¹ : Rˣ) : R) * ((t : R) - 1)]

/-- The **coloured Burau matrix** of a word `w` in the generators of the braid group on `n` strands
and their inverses, for the colours `c` of the strands at the top: the product, in the order of the
word, of one matrix for each letter. At the letter `(i, true)`, the generator `σ i`, let `s` and `t`
be the colours of the strands that arrive in the positions `i` and `i + 1`. Its matrix is the
identity except for the two-by-two block with the rows `(1 - s, t)` and `(1, 0)` in the rows and
columns `i`, `i + 1`. For the letter `(i, false)`, the inverse of `σ i`, the block has the rows
`(0, 1)` and `(s⁻¹, s⁻¹ (t - 1))`. Below the letter the colours `s` and `t` have changed places.

The entry in the row `k` and the column `l` is a Fox derivative: the free generator of the upper end
`k`, written in those of the lower ends, is derived with respect to the generator of the lower end
`l`, and each generator is then replaced by the colour of its end.

See more: standard notion (H. R. Morton, The multivariable Alexander polynomial for a closed braid; D. Cimasoni and V. Turaev, A Lagrangian representation of tangles)
Convention: words are read downwards, rows belong to upper and columns to lower ends of strands, and in `σ i` the strand from the upper left, of colour `s`, passes under; for equal colours `t` the block has the rows `(1 - t, t)` and `(1, 0)`. Others take the transposed matrices or rescale the basis. -/
def colouredBurau : (Fin n → Rˣ) → List (Fin (n - 1) × Bool) → Matrix (Fin n) (Fin n) R
  | _, [] => 1
  | c, (i, b) :: w =>
    Burau.blockMat (colouredBurauBlock (c (Burau.lo i)) (c (Burau.hi i)) b) i *
      colouredBurau (c ∘ Braid.BraidGroup.adjSwap n i) w

end Published3
