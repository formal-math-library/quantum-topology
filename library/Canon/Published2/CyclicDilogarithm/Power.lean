/-
The powers of the cyclic dilogarithms that are polynomials.
-/
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Powers of the cyclic dilogarithms

The cyclic dilogarithm `D_n(x; q)` and its variant `D̸_n(x; q)` are `n`-th roots of polynomials in
`x` and `q` with integer coefficients.  These polynomials, which need no choice of a root, are
defined here over any commutative ring.

When `ζ` is a primitive `n`-th root of unity, `D_n(x; ζ)` normalises the cyclic quantum dilogarithm,
and `D̸_n(x; ζ⁻¹)`, the product of the `(1 - ζ ^ a x) ^ ((n - a) / n)` for `0 ≤ a < n`, its inverse.

## Main definitions

* `Published2.CyclicDilogarithm.power n x q`: the `n`-th power of `D_n(x; q)`.
* `Published2.CyclicDilogarithm.powerFull n x q`: the `n`-th power of `D̸_n(x; q)`.
-/

namespace Published2.CyclicDilogarithm

variable {R : Type*} [CommRing R]

/-- The **`n`-th power of the cyclic dilogarithm** `D_n(x; q)`: the product over `1 ≤ k < n` of the
powers `(1 - q ^ k x) ^ k`.  It is a polynomial in `x` with constant term `1`, here over any
commutative ring.

See more: garoufalidis-kashaev-evaluation-state-integrals p.3
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.18 -/
def power (n : ℕ) (x q : R) : R :=
  ∏ k ∈ Finset.Ico 1 n, (1 - q ^ k * x) ^ k

/-- The **`n`-th power of the variant** `D̸_n(x; q)` **of the cyclic dilogarithm**: the product over
`1 ≤ k ≤ n` of the powers `(1 - x q ^ k) ^ k`, here over any commutative ring.

See more: garoufalidis-kashaev-evaluation-state-integrals p.3 -/
def powerFull (n : ℕ) (x q : R) : R :=
  ∏ k ∈ Finset.Icc 1 n, (1 - x * q ^ k) ^ k

end Published2.CyclicDilogarithm
