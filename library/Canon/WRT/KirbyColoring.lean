/-
The Kirby colouring of the solid torus over the ring of Laurent polynomials.
-/
import Canon.WRT.KirbyColor
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Kirby colouring over `ℤ[A, A⁻¹]`

The Kauffman bracket skein module of the solid torus over the ring `ℤ[A, A⁻¹]` of Laurent
polynomials is the polynomial ring `ℤ[A, A⁻¹][z]`, the variable `z` being the core of the solid
torus.  For a level `r` it contains the Kirby colouring `ω_r`.  Every other ring with a unit `A`
receives this element by sending the variable `A` to that unit; at a root of unity of order `4r`,
or of order `2r` for odd `r`, it is the colour of the surgery formulas for the invariants of
3-manifolds.

## Main definitions

* `WRT.laurentVariable`: the variable `A` of `ℤ[A, A⁻¹]`, as a unit.
* `WRT.kirbyColoring r`: the Kirby colouring `ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i`.
-/

open Polynomial
open scoped LaurentPolynomial
open LaurentPolynomial (T T_add)

noncomputable section

namespace WRT

/-- The variable `A` of the ring `ℤ[A, A⁻¹]` of Laurent polynomials, as a unit of that ring; its
inverse is the monomial `A⁻¹`. -/
def laurentVariable : (ℤ[T;T⁻¹])ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add]; simp
  inv_val := by rw [← T_add]; simp

/-- The Kirby colouring `ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i` of level `r`, as an element of the
polynomial ring `ℤ[A, A⁻¹][z]` over the Laurent polynomials, which stands for the Kauffman
bracket skein module of the solid torus: `z` is the core of the solid torus, `e_i` is the `i`-th
Chebyshev polynomial (`e_0 = 1`, `e_1 = z`, `z e_j = e_{j+1} + e_{j-1}`), and `⟨e_i⟩` is the
Kauffman bracket of the unknot coloured by `e_i`, the value of `e_i` at `-A² - A⁻²`.  It is the
colour `WRT.kirbyColor` of the ring `ℤ[A, A⁻¹]` at its variable `A`.

See more: detcherry-kalfagianni-yang-tv-volume p.6
See more: detcherry-kalfagianni-yang-tv-volume p.6
Convention: the element is taken over the Laurent polynomials in `A`, before `A` is made a root of unity; a ring with a unit `A` receives it by sending the variable to that unit; it is formed for every `r`, the sources asking `r ≥ 3`, and is `0` for `r ≤ 1`, where the sum is empty; only `ω_r` is formed: the element `ω'_r` of an odd level, the sum of the terms of even index, and the constants `κ_r` of the sources are not part of it. -/
def kirbyColoring (r : ℕ) : (ℤ[T;T⁻¹])[X] :=
  kirbyColor laurentVariable r

end WRT

end
