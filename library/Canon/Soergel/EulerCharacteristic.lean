import Canon.Soergel.HochschildHomology
import Canon.Soergel.Rouquier
import Canon.Braid.ExponentSum
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.LaurentSeries

/-!
# The Euler characteristic of triply graded homology

The triply graded homology of a complex of graded bimodules has a graded Euler characteristic in
two variables `a` and `q`: the Hochschild degree gives the power of `a`, the polynomial degree
the power of `q`, and the parity of the sum of the Hochschild degree and the cohomological
degree gives the sign.  For the Rouquier complex of a braid word, normalised by the number of
strands and by the exponent sum of the word, it is the HOMFLY-PT polynomial of the closure of
the braid.

## Main definitions

* `Soergel.braidEulerCharacteristic n β`: the Euler characteristic of the triply graded
  homology of the braid word `β` on `n` strands, normalised by `n` and by the exponent sum of
  `β`, as a Laurent series in `q` whose coefficients are Laurent polynomials in `a`.

It is the value, at the Rouquier complex of `β` and the exponent sum of `β`, of the helper
`Soergel.eulerCharacteristic M w`, the Euler characteristic of the triply graded homology of
any complex `M` of graded bimodules, normalised by an integer `w`; the helper
`Soergel.eulerCoeff M w m` is its coefficient of `q ^ m`.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- The coefficient of `q ^ m` in the Euler characteristic of the triply graded homology of a
complex `M` of graded bimodules over the polynomial ring in `n` variables, normalised by the
integer `w`: the sum over all Hochschild degrees `i` and cohomological degrees `j` of
`(-1) ^ (i + j) * a ^ (2 * i - n - w)` times the rank of the homology in the degree
`(i, m - n, j)`.  A homology group of infinite rank counts with the rank zero, and the sum is
zero if infinitely many of its terms are not zero. -/
def eulerCoeff (M : BimoduleComplex k n) (w m : ℤ) : LaurentPolynomial ℤ :=
  ∑ᶠ x : ℤ × ℤ,
    (((x.1 + x.2).negOnePow : ℤ) * (Module.finrank k (tripleHomology M x.1 (m - n) x.2) : ℤ)) •
      (LaurentPolynomial.T (2 * x.1 - n - w) : LaurentPolynomial ℤ)

/-- `eulerCharacteristic M w` is the Euler characteristic of the triply graded homology of a
complex `M` of graded bimodules over the polynomial ring in `n` variables, normalised by the
integer `w`: the sum over all degrees `(i, p, j)` of
`(-1) ^ (i + j) * rank H^{i,p,j}(M) * a ^ (2 * i - n - w) * q ^ (p + n)`,
a Laurent series in `q` whose coefficients are Laurent polynomials in `a` with integer
coefficients.  Here `i` is the Hochschild degree, `p` the polynomial degree and `j` the
cohomological degree.  A homology group of infinite rank counts with the rank zero, a
coefficient with infinitely many non-zero terms is zero, and the series is zero if its
coefficients do not vanish below some power of `q`. -/
def eulerCharacteristic (M : BimoduleComplex k n) (w : ℤ) : LaurentSeries (LaurentPolynomial ℤ) :=
  open Classical in
  if h : BddBelow (Function.support (eulerCoeff M w)) then
    HahnSeries.ofSuppBddBelow (eulerCoeff M w) h
  else 0

/-- `braidEulerCharacteristic n β` is the Euler characteristic of the triply graded homology of
the braid word `β` on `n` strands, in the normalisation in which it is an invariant of the
closure of the braid: with `H^{i,p,j}` the part of Hochschild degree `i`, polynomial degree `p`
and cohomological degree `j` of the triply graded homology of the Rouquier complex of `β` over
`ℚ`, and `e` the exponent sum of `β`, it is the sum over all degrees of
`(-1) ^ (i + j) * dim H^{i,p,j} * a ^ (2 * i - n - e) * q ^ (p + n)`,
a Laurent series in `q` whose coefficients are Laurent polynomials in `a` with integer
coefficients.  The Rouquier complex is the one over the polynomial ring `ℚ[x₁, …, xₙ]` in all
`n` variables, so this is the unreduced Euler characteristic: the empty word on one strand,
whose closure is the unknot, has the value `(a - a⁻¹) / (q - q⁻¹)`.  By
`Soergel.eulerCharacteristic_rouquierEH_eq_homflyPT`, for `n ≥ 1` every `H^{i,p,j}` has finite
dimension, for each `p` only finitely many are not zero, and the `p` with a non-zero
`H^{i,p,j}` are bounded below: no default of `eulerCoeff` and `eulerCharacteristic` is taken.

See more: standard textbooks
Convention: unreduced (full polynomial ring, unknot `(a-a⁻¹)/(q-q⁻¹)`); sign `(-1)^(i+j)` at `a^(2i-n-e) q^(p+n)`, `i` Hochschild, `p` polynomial, `j` cohomological degree, `n` strands, `e` exponent sum; infinite ranks or sums, series in `q` unbounded below would count as 0; none occurs for a braid word. -/
def braidEulerCharacteristic (n : ℕ) (β : List (Fin (n - 1) × Bool)) :
    LaurentSeries (LaurentPolynomial ℤ) :=
  eulerCharacteristic (rouquierEH ℚ n β)
    (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk β))))

end Soergel
