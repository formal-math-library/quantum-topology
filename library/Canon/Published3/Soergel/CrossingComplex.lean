/-
The Rouquier complex of a single crossing.
-/
import Canon.Soergel.Rouquier

/-!
# The Rouquier complex of a crossing

The Rouquier complex of a braid word is the tensor product of two-term complexes, one for each
letter. This file names the complex of one letter.

## Main definition

* `Published3.crossingComplex k n x`: the Rouquier complex of the letter `x`.
-/

namespace Published3

open Soergel

/-- The **Rouquier complex of a crossing**, a complex of graded bimodules over the polynomial ring
`R` in `n` variables: for the generator `σ_i` the complex `F(σ_i) = (B_i → R(1))`, whose
differential is the multiplication, and for its inverse the complex `F(σ_i⁻¹) = (R(-1) → B_i)`. In
both of them the bimodule `B_i` is in homological degree zero.

See more: elias-hogancamp-torus-link-homology p.17
Convention: a crossing is a pair `(i, e)`, with `(i, true)` the generator of the strands `i`, `i + 1` (counted from zero) and `(i, false)` its inverse; the map of the inverse, which the source leaves implicit, is `1 ↦ x_i ⊗ 1 - 1 ⊗ x_(i+1)`; the coefficients form any commutative ring. -/
noncomputable def crossingComplex (k : Type) [CommRing k] (n : ℕ) (x : Fin (n - 1) × Bool) :
    BimoduleComplex k n :=
  if x.2 then positiveEH k n x.1 else negativeEH k n x.1

end Published3
