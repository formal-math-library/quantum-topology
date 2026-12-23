import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.Algebra.BigOperators.Fin

open Finset

section QMultinomial

variable {R : Type*} [CommRing R]

/-- The q-multinomial coefficient `[n choose i]_q = [n]_q! / ([i₁]_q! ⋯ [i_p]_q!)` of a tuple
`i = (i₁, …, i_p) ∈ S(n, p)` (`n = i₁ + ⋯ + i_p`), for a unit `q` of a commutative ring, with the
unbalanced q-integers `[m]_q = 1 + q + ⋯ + q^{m-1}`. It is defined without division as the
product `∏_{j=1}^{p} [s_j choose i_j]_q` of Gaussian binomial coefficients, `s_j = i₁ + ⋯ + i_j`.
See more: Habiro, *A unified Witten–Reshetikhin–Turaev invariant for integral homology spheres*,
§14.2, unnumbered.
Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
def qMultinomial (q : Rˣ) {p : ℕ} (i : Fin p → ℕ) : R :=
  ∏ j : Fin p, qBinomialNat q (Fin.partialSum i j.succ) (i j)

end QMultinomial

namespace QuantumSl2

/-- The exponent `f(i) = ∑_{j=1}^{p-1} (s_j² + s_j)`, `s_j = i₁ + ⋯ + i_j`, of `q` in the
expansion of the powers of the ribbon element of `U_h(sl₂)`; the last partial sum `s_p = n`
does not occur. With `0`-based indices the sum runs over `j : Fin p` with `j + 1 < p`, and
`s_{j+1} = Fin.partialSum i j.succ`.
See more: Habiro, *A unified Witten–Reshetikhin–Turaev invariant for integral homology spheres*,
§14.2, unnumbered.
Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
def ribbonPowerQExponent {p : ℕ} (i : Fin p → ℕ) : ℕ :=
  ∑ j ∈ univ.filter (fun j : Fin p => (j : ℕ) + 1 < p),
    (Fin.partialSum i j.succ ^ 2 + Fin.partialSum i j.succ)

/-- The exponent `g(i) = ∑_{j=1}^{p} (p - j) i_j` of `K²` in the expansion of the powers of the
ribbon element of `U_h(sl₂)`: the first entry has weight `p - 1`, the last weight `0`. With
`0`-based indices the weight of `i j` is `p - 1 - j`.
See more: Habiro, *A unified Witten–Reshetikhin–Turaev invariant for integral homology spheres*,
§14.2, unnumbered.
Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
def ribbonPowerKExponent {p : ℕ} (i : Fin p → ℕ) : ℕ :=
  ∑ j : Fin p, (p - 1 - (j : ℕ)) * i j

end QuantumSl2
