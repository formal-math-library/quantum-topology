import Canon.Skein.LensSpace
import Mathlib.Data.Complex.Basic

/-!
# The Hoste–Przytycki spanning theorem for lens spaces (statement)
-/

namespace Skein

/-- **Hoste–Przytycki, after Frohman–Gelca (Theorem 5).**  Let `p > 0` and `q ≠ 0` be integers and
`(a p; b q)` an integer matrix of determinant `-1`, and let `ζ` be a non-zero complex number.  The
Kauffman bracket skein module of the lens space `L(p, q)` at `ζ`, presented as the tensor product
of the skein modules of two solid tori over the skein algebra of the torus, is spanned over `ℂ` by
the `⌊p/2⌋ + 1` elements `1 ⊗ αᵏ`, `0 ≤ k ≤ ⌊p/2⌋`.

Catalogue: qt-thm-hoste-przytycki-spanning-theorem-for-lens-space-skein-module
First proved or stated (we believe): Hoste, Przytycki (1993), The (2,∞)-skein module of lens spaces; a generalization of the Jones polynomial; Frohman, Gelca (2000), Skein modules and the noncommutative torus [tensor product form and proof]. -/
theorem LensSkein.span_corePow (ζ : ℂˣ) (a b q : ℤ) (p : ℕ) (hp : 0 < p) (hq : q ≠ 0)
    (hdet : a * q - b * p = -1) :
    Submodule.span ℂ (Set.range fun k : Fin (p / 2 + 1) => LensSkein.corePow ℂ ζ a b p q k) = ⊤ :=
  sorry

end Skein
