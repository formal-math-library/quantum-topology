/-
The Kirby colour of the Kauffman bracket skein module of the solid torus.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The Kirby colour

The Kauffman bracket skein module of the solid torus is the polynomial ring `R[z]`: the monomial
`z ^ k` stands for `k` parallel copies of the core.  Surgery invariants of 3-manifolds at a root
of unity are obtained by colouring every component of a surgery link with one particular
polynomial, the Kirby colour.

## Main definitions

* `WRT.kirbyColor A r`: the Kirby colour `ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i`.
-/

open Polynomial

namespace WRT

variable {R : Type*} [CommRing R]

/-- The Kirby colour `ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i` of level `r`, for a unit `A` of a commutative
ring `R`.  It is a polynomial in one variable `z` over `R`; the polynomial ring stands for the
Kauffman bracket skein module of the solid torus, `z ^ k` being `k` parallel copies of the core.
Here `e_i` is the `i`-th Chebyshev polynomial, given by `e_0 = 1`, `e_1 = z` and
`z e_j = e_{j+1} + e_{j-1}` (Mathlib's `Polynomial.Chebyshev.S R i`), and `⟨e_i⟩` is the value of
`e_i` at `-A² - A⁻²`: the Kauffman bracket of the unknot coloured by `e_i`, equal to
`(-1)^i [i+1]`.  For `r ≤ 1` the sum is empty and the Kirby colour is `0`.

See more: detcherry-kalfagianni-yang-tv-volume p.6
See more: habiro-unified-wrt p.37
Convention: `R` is any commutative ring with a unit `A`; the colour is written in the Chebyshev basis `e_i`; the second source's `Ω_r`, the sum of the `V_i` with the quantum integers of `i + 1` as coefficients, is this element with `V_i = (-1)^i e_i`; for `r ≤ 1` the sum is empty and the colour is `0`. -/
noncomputable def kirbyColor (A : Rˣ) (r : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (r - 1),
    C ((Chebyshev.S R i).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))) * Chebyshev.S R i

end WRT
