/-
The plethysm of a Schur function with a power sum.
-/
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.Lemmas.SymmetricFunction.SchurBasis

/-!
# The plethysm of a Schur function with a power sum

The plethysm `f[p_m]` of a symmetric function `f` with the power sum `p_m` is the symmetric function
`f(x₁ ^ m, x₂ ^ m, …)`.  For a Schur function it is an integral combination of Schur functions.

## Main definitions

* `Published2.plethysmCoeff hm lam nu`: the coefficient of `s_ν` in `s_λ[p_m]`.
-/

noncomputable section

namespace Published2

open SymmetricFunction

/-- The coefficient of the Schur function `s_ν` when the *plethysm* `s_λ[p_m]`, for `m ≥ 1`, is
expanded in the basis of Schur functions.  The plethysm with `p_m` is the endomorphism of the ring
of symmetric functions over `ℤ` that sends `p_k` to `p_(m k)` for every `k ≥ 1`; there is exactly
one.

See more: maulik-stable-pairs-homfly p.15
Convention: the source writes `f[p_m]` as `f(x₁ ^ m, x₂ ^ m, …)`; an endomorphism of the symmetric functions does this exactly when it has the given values on the power sums. -/
def plethysmCoeff {m : ℕ} (hm : 0 < m) (lam nu : YoungDiagram) : ℤ :=
  (schurBasis ℤ).repr ((existsUnique_isPowerSumPlethysm hm).choose (schur ℤ lam)) nu

end Published2
