/-
The power sums in the ring of symmetric functions.
-/
import Canon.SymmetricFunction.Schur

/-!
# Power sums

In the ring of symmetric functions `R[h₁, h₂, …]` the power sums `p_k` are determined by Newton's
recursion `k h_k = ∑ p_i h_(k - i)`, the sum over `1 ≤ i ≤ k`.

## Main definitions

* `SymmetricFunction.powerSum R k`: the power sum `p_k`.
* `SymmetricFunction.IsPowerSumPlethysm m ψ`: `ψ` is the plethysm with `p_m`.
-/

noncomputable section

namespace SymmetricFunction

open MvPolynomial

/-- The power sum `p_k = x₁ ^ k + x₂ ^ k + ⋯` in the ring of symmetric functions `R[h₁, h₂, …]`,
given by Newton's recursion `p_k = k h_k - ∑ p_i h_(k - i)`, the sum over `1 ≤ i < k`.  Its value
for `k = 0` plays no part and is `0`.

See more: morton-manchon-geometrical-relations-plethysms p.8
See more: standard textbooks
Convention: the variable with index m stands for h_(m+1), as for SymmetricFunction.complete; p₀ is set to 0. -/
def powerSum (R : Type*) [CommRing R] : ℕ → MvPolynomial ℕ R
  | 0 => 0
  | k + 1 => ((k + 1 : ℕ) : MvPolynomial ℕ R) * complete R ((k : ℤ) + 1) -
      ∑ i : Fin k, powerSum R ((i : ℕ) + 1) * complete R ((k : ℤ) - (i : ℕ))

/-- The ring endomorphism `ψ` of the symmetric functions over `ℤ` is the Adams operation `ψ_m` of
this ring: it sends every power sum `p_k`, `k ≥ 1`, to `p_(m k)`.

See more: standard textbooks
Convention: the operation is given by its values on the power sums, which fix a ring endomorphism as these generate the functions with rational coefficients; meant for m ≥ 1. -/
def IsPowerSumPlethysm (m : ℕ) (ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ) : Prop :=
  ∀ k : ℕ, 0 < k → ψ (powerSum ℤ k) = powerSum ℤ (m * k)

end SymmetricFunction
