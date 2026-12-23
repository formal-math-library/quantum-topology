import Canon.Lemmas.Links2.Izumi.OrderThree
import Canon.Published2.Haagerup.StructureConstants

/-!
# Tests for Izumi's structure constants

* They solve Izumi's equations, so that `ρ` sends a Cuntz family to a Cuntz family.
* The matrix is hermitian, it is not symmetric, and its rotation is trivial.
* The values at `(0, 0)` and `(1, 0)`, and the sums of the moduli of the rows.
-/

namespace Published2.Haagerup.StructureConstantsSanity

/-- The structure constants solve Izumi's equations. -/
theorem isSolution : Izumi.IsSolution structureConstant := isSolution_structureConstant

/-- With the structure constants the images of a Cuntz family under `ρ` are a Cuntz family. -/
theorem isCuntzFamily {𝔄 : Type*} [CStarAlgebra 𝔄] {v : Option (ZMod 3) → 𝔄} (hv : IsCuntzFamily v) :
    IsCuntzFamily (Izumi.rhoFamily structureConstant v) :=
  Izumi.isCuntzFamily_rhoFamily hv isSolution_structureConstant

/-- The matrix of the structure constants is hermitian. -/
theorem star_eq (h k : ZMod 3) : star (structureConstant h k) = structureConstant k h :=
  star_structureConstant h k

/-- The matrix is invariant under the rotation of order three. -/
theorem rotate (h k : ZMod 3) : structureConstant (-k) (h - k) = structureConstant h k :=
  isSolution_structureConstant.rotate h k

/-- The sum of the first column. -/
theorem sum_zero : ∑ h, structureConstant h 0 = -(Izumi.dim (ZMod 3) : ℂ)⁻¹ :=
  isSolution_structureConstant.sum_zero

/-- The rows of the matrix have the length one, except for the first. -/
theorem sum_mul (h : ZMod 3) : ∑ g, structureConstant h g * structureConstant g h =
    1 - if h = 0 then (Izumi.dim (ZMod 3) : ℂ)⁻¹ else 0 := by
  rw [← isSolution_structureConstant.sum_mul_self h]
  exact Finset.sum_congr rfl fun g _ => mul_comm _ _

/-- The value at the neutral element. -/
theorem zero_zero : structureConstant 0 0 = (7 - √13) / 6 := by
  have h0 : (√13 : ℂ) ^ 2 = 13 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  rw [structureConstant, if_pos rfl, dim_sub_one_inv, dim_eq]
  push_cast
  linear_combination h0 / 12

/-- The value at `(1, 0)`. -/
theorem one_zero : structureConstant 1 0 = (1 - √13) / 6 := by
  rw [structureConstant, if_neg (by decide), if_neg (by decide), if_neg (by decide), dim_sub_one_inv, dim_eq]
  push_cast
  ring

/-- The matrix is not symmetric: its other two values are not real. -/
theorem ne : structureConstant 1 2 ≠ structureConstant 2 1 := fun h => by
  have h0 : (√(4 * Izumi.dim (ZMod 3) - 1) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 ?_).ne'
    have : (0 : ℝ) ≤ √13 := Real.sqrt_nonneg _
    rw [dim_eq]
    linarith
  rw [structureConstant, structureConstant, if_neg (by decide), if_pos rfl, if_neg (by decide),
    if_neg (by decide), if_pos rfl] at h
  have h1 := mul_left_cancel₀ (inv_ne_zero dim_sub_one_ne_zero) h
  exact mul_ne_zero Complex.I_ne_zero h0 (by linear_combination h1)

end Published2.Haagerup.StructureConstantsSanity
