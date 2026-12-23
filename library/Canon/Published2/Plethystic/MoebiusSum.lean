/-
Möbius inversion with Adams operations.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius inversion with Adams operations

In the plethystic exponential `Exp (∑ₙ b n xⁿ) = exp (∑ₛ ∑ₙ ψₛ(b n) xˢⁿ / s)` the Adams operation
`ψₛ` acts on the coefficients, by raising a variable `q` to the power `s`.  The plethystic logarithm
recovers the coefficients `b n` by Möbius inversion.

## Main definitions

* `Published2.Plethystic.moebiusSum ψ r g`: the sum `∑_{s ∣ g} μ(s) ψₛ(r (g / s))`.
-/

namespace Published2.Plethystic

/-- The Möbius inverse, for the Adams operations `ψₛ` of a commutative ring `A`, of a sequence `r`
of elements of `A`: its member at `g ≥ 1` is the sum of `μ(s) ψₛ(r (g / s))` over the divisors `s`
of `g`, where `μ` is the Möbius function.  For rational functions or Laurent polynomials of a
variable `q` the operation `ψₛ` replaces `q` by `qˢ`.

It undoes the sum over divisors `r g = ∑_{s ∣ g} ψₛ(b (g / s))`.  If `r g / g` are the coefficients
of the logarithm of a power series `P` with constant term `1`, then the sums, divided by `g`, are
the coefficients of the plethystic logarithm of `P`; for the generating series of a quiver these
are, up to a factor, its Donaldson–Thomas invariants.

See more: standard textbooks
Convention: `ψ` is any family of ring endomorphisms, the usual ones having `ψ₁ = id` and `ψₛ ψₜ = ψₛₜ`; at `g = 0` the sum is `0`. -/
def moebiusSum {A : Type*} [CommRing A] (ψ : ℕ → A →+* A) (r : ℕ → A) (g : ℕ) : A :=
  ∑ s ∈ g.divisors, (ArithmeticFunction.moebius s : A) * ψ s (r (g / s))

end Published2.Plethystic
