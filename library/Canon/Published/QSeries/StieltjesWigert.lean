/-
The Stieltjes–Wigert polynomials.
-/
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.Algebra.Polynomial.Basic

/-!
# The Stieltjes–Wigert polynomials

The Stieltjes–Wigert polynomials are the orthogonal polynomials of the log-normal weight
`exp (-(log x) ^ 2 / (2 g))` on the positive half-line, written in the variable `√q x` with
`q = exp (-g)`. They are terminating basic hypergeometric series, with Gaussian binomial
coefficients times `q ^ (i ^ 2)` as coefficients.

* `Published.QSeries.stieltjesWigert q n` is the polynomial of degree `n`.
-/

open Polynomial

namespace Published.QSeries

/-- The *Stieltjes–Wigert polynomial* of degree `n` with parameter `q`, the sum over `i ≤ n` of the
terms `[n choose i]_q * q ^ (i ^ 2) * (-X) ^ i`.

See more: standard textbooks
Convention: sources differ in the constant factor; here the polynomial is the series `₁φ₁ (q⁻ⁿ; 0; q, -q ^ (n + 1) X)`, with constant term `1`; Koekoek and Swarttouw divide it by `(1 - q) ⋯ (1 - q ^ n)`, Szegő makes it orthonormal. The parameter is any unit of a commutative ring. -/
noncomputable def stieltjesWigert {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (n + 1), C (qBinomial q n i * (q : R) ^ i ^ 2) * (-X) ^ i

end Published.QSeries
