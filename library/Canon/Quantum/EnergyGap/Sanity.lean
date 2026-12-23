import Canon.Quantum.CommutingProjectors
import Canon.Quantum.HamiltonianSchema
import Canon.Triangulation.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Canon.Quantum.GroundSpace.Sanity
import Canon.Quantum.HamiltonianSchema.Sanity
import Canon.Triangulation.Basic.Sanity
import Canon.Lemmas.ComplementaryLemmas.Quantum.EnergyLevel
import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Quantum.StarWeightedSchema
import Canon.Lemmas.Quantum.ZeroSchema
import Canon.Lemmas.Triangulation.SphereFan
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic

/-!
# Families of level sets and eigenvalues of the product-state schema

Families of level sets: upper levels that come together; two lowest levels that come together
exponentially fast; a gap that closes like `1 / n`, although some level stays far from all others;
two lowest states that have one energy at some sizes and split at others.

Schemas: the eigenvalues of the product-state schema.
-/

namespace Quantum

namespace HamiltonianSchema.IsGapped.Test

open HamiltonianSchema.Test

/-! ### Families of level sets -/

/-- The levels `0`, `1` and `1 + 1 / (n + 1)`, for the size `n`: upper levels that come
together. -/
def upperClosingLevels (n : ℕ) : Set ℝ :=
  {0, 1, 1 + 1 / ((n : ℝ) + 1)}

/-- The levels `0`, `exp (-(n + 1))` and `1`, for the size `n`: two lowest levels that come
together exponentially fast. -/
noncomputable def expCloseLevels (n : ℕ) : Set ℝ :=
  {0, Real.exp (-((n : ℝ) + 1)), 1}

/-- The levels `0`, `1 / (n + 1)` and `10`, for the size `n`: a gap that closes like
`1 / (n + 1)` under a level that stays far away. -/
def closingLevels (n : ℕ) : Set ℝ :=
  {0, 1 / ((n : ℝ) + 1), 10}

/-- The energies `0`, `0` and `1` for even `n`, and `0`, `exp (-(n + 1))` and `1` for odd `n`, for
the size `n`: two lowest states which have one energy at some sizes and split at others. -/
noncomputable def meetingEnergies (n : ℕ) : Fin 3 → ℝ :=
  ![0, if Even n then 0 else Real.exp (-((n : ℝ) + 1)), 1]

/-- For large `n`, the number `1 / (n + 1)` is below `Λ` and above `exp (-(ξ n))`. -/
theorem exists_nat_inv_lt_and_exp_lt {Λ ξ : ℝ} (hΛ : 0 < Λ) (hξ : 0 < ξ) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) < Λ ∧ Real.exp (-(ξ * n)) < 1 / ((n : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / Λ) (2 / ξ ^ 2))
  have hn1 : 1 / Λ < n := (le_max_left _ _).trans_lt hn
  have hn2 : 2 / ξ ^ 2 < n := (le_max_right _ _).trans_lt hn
  have hnpos : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 1 / Λ).trans hn1
  refine ⟨n, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hΛ] at hn1
    nlinarith
  · rw [Real.exp_neg, ← one_div]
    apply one_div_lt_one_div_of_lt (by positivity)
    have h2 : 2 < ξ ^ 2 * n := by rwa [div_lt_iff₀' (by positivity)] at hn2
    have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ ξ * n)
    nlinarith

/-! ### Schemas -/

/-- The eigenvalues of the Hamiltonian of the product-state schema on a triangulation of a
closed surface are the energies of the configurations. -/
theorem hasEigenvalue_productSchema_iff (c : Set ℕ) {n : ℕ}
    {K : AbstractSimplicialComplex (Fin n)} (hK : IsSurfaceComplex K) (E : ℝ) :
    Module.End.HasEigenvalue (((productSchema c).hamiltonian K :
        EuclideanSpace ℂ (sites c K → Fin 2) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin 2)) :
        EuclideanSpace ℂ (sites c K → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (sites c K → Fin 2))
        (E : ℂ) ↔ E ∈ Set.range (productEnergy c K) := by
  rw [productSchema_hamiltonian c hK]
  exact hasEigenvalue_diagonalHamiltonian_iff _ E

end HamiltonianSchema.IsGapped.Test

end Quantum
