/-
The modified Macdonald functions of Garsia and Haiman.
-/
import Canon.SymmetricFunction.Macdonald
import Canon.SymmetricFunction.PowerSumSpecialization

/-!
# Modified Macdonald functions

The modified function of a partition comes from the integral form of its Macdonald function at
`(q, t⁻¹)` by rescaling the power sums.

## Main definitions

* `SymmetricFunction.powerSumScaling c`: the homomorphism with `p_k ↦ c_k p_k`.
* `SymmetricFunction.IsModifiedMacdonald q t μ H`: `H` is the modified Macdonald function of `μ`.
-/

noncomputable section

namespace SymmetricFunction

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The homomorphism of symmetric functions over a field of characteristic zero that multiplies
each power sum `p_k`, `k ≥ 1`, by `c k`.  With `c k = (1 - t^(-k))⁻¹` it is the plethystic
substitution `X ↦ X / (1 - t⁻¹)`.

See more: gorsky-negut-refined-knot-invariants p.13
Convention: a generalisation of the source's homomorphism, its case c k = (1 - t^(-k))⁻¹; the value c 0 plays no part. -/
def powerSumScaling (c : ℕ → K) : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K :=
  aeval fun m => completeOfPowerSum (fun k => c k • powerSum K k) (m + 1)

/-- The factor `∏ (1 - q^a t^(l+1))` over the boxes of a diagram, `a` the arm and `l` the leg,
by which the integral form differs from the Macdonald function. -/
def integralFormFactor (q t : K) (μ : YoungDiagram) : K :=
  ∏ b ∈ μ.cells, (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t ^ (μ.colLen b.2 - b.1))

/-- The symmetric function `H` is the modified Macdonald function `H̃_μ(q, t)`: it is
`t^(n(μ))` times the image under `p_k ↦ p_k / (1 - t^(-k))` of the integral form
`J_μ(q, t⁻¹) = ∏ (1 - q^a t^(-(l+1))) P_μ(q, t⁻¹)`, where `n(μ)` is the sum of the row indices of
the boxes, counted from `0`.

See more: gorsky-negut-refined-knot-invariants p.13
Convention: arms run along the rows λ_i and legs down the columns, so that the row of two boxes has h₂ + q e₂ with e₂ = s_(1,1); no modified function where no Macdonald function exists at (q, t⁻¹); at t = 0, outside the source's domain, t⁻¹ is read as 0, a default. -/
def IsModifiedMacdonald (q t : K) (μ : YoungDiagram) (H : MvPolynomial ℕ K) : Prop :=
  ∃ P, IsMacdonaldFunction q t⁻¹ μ P ∧
    H = (t ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q t⁻¹ μ) •
      powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) P

end SymmetricFunction

end
