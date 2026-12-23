/-
Multiple polylogarithms of one variable.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Multiple polylogarithms of one variable

The multiple polylogarithm `Li_{a₁,…,aₙ}(z)` is the sum of `z ^ kₙ / (k₁ ^ a₁ ⋯ kₙ ^ aₙ)` over the
positive integers `k₁ < ⋯ < kₙ`.  It is the iterated integral from `0` to `z` of a word in the two
forms `dt / t` and `dt / (1 - t)`.

## Main definitions

* `Published2.Polylogarithm.multiple a z`: the value `Li_{a₁,…,aₙ}(z)`.
* `Published2.Polylogarithm.coefficient a m`: its Taylor coefficient of degree `m` at zero.
-/

noncomputable section

namespace Published2.Polylogarithm

/-- The multiple polylogarithm `Li_{a₁,…,aₙ}(z)` of one variable, for a list `a = [a₁, …, aₙ]` of
exponents: the sum of `z ^ kₙ / (k₁ ^ a₁ ⋯ kₙ ^ aₙ)` over all strictly increasing `n`-tuples
`k₁ < ⋯ < kₙ` of positive integers.  The tuples are the order embeddings of `Fin n` into `ℕ+`, and
`kₙ` is written as the largest of their entries.

See more: cdm-vassiliev-book p.290
Convention: the sum is unconditional and converges for `|z| < 1`; where it does not converge the value is `0`; the empty list has the value `1`. -/
def multiple (a : List ℕ) (z : ℂ) : ℂ :=
  ∑' k : Fin a.length ↪o ℕ+, z ^ (Finset.univ.sup fun i => (k i : ℕ)) *
    ∏ i : Fin a.length, (((k i : ℕ) : ℂ) ^ a[i])⁻¹

/-- The Taylor coefficient of degree `m` at zero of the multiple polylogarithm `Li_{a₁,…,aₙ}`: the
sum of `1 / (k₁ ^ a₁ ⋯ kₙ ^ aₙ)` over the finitely many strictly increasing `n`-tuples
`k₁ < ⋯ < kₙ = m` of positive integers whose largest entry is `m`, a rational number.

See more: cdm-vassiliev-book p.290
Convention: for the empty list the coefficient is `1` in degree zero and `0` otherwise. -/
def coefficient (a : List ℕ) (m : ℕ) : ℚ :=
  ∑ᶠ (k : Fin a.length ↪o ℕ+) (_ : (Finset.univ.sup fun i => (k i : ℕ)) = m),
    ∏ i : Fin a.length, (((k i : ℕ) : ℚ) ^ a[i])⁻¹

end Published2.Polylogarithm

end
