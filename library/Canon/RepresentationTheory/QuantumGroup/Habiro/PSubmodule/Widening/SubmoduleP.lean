import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule
import Mathlib.RingTheory.Algebraic.Basic

namespace PSubmoduleWidening.SubmoduleP

open Polynomial QuantumSl2

/-- The instance: at `v = 2` in `ℚ`, `ℤ[q, q⁻¹]` contains `v⁻¹ = 1/2`, since
`1/2 = 2 · q⁻¹` with `q = 4`. -/
theorem half_mem_qLaurentSubalgebra :
    (1 / 2 : ℚ) ∈ qLaurentSubalgebra (Units.mk0 (2 : ℚ) two_ne_zero) := by
  have h4 : (((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 2)⁻¹ ∈
      qLaurentSubalgebra (Units.mk0 (2 : ℚ) two_ne_zero) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have h2 : (2 : ℚ) ∈ qLaurentSubalgebra (Units.mk0 (2 : ℚ) two_ne_zero) := by
    simp
  have he : (1 / 2 : ℚ) = 2 * (((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 2)⁻¹ := by
    norm_num
  rw [he]
  exact mul_mem h2 h4

/-- The instance, for `P`: at `v = 2` in `ℚ`, the constant `1/2 = v⁻¹` lies in `P`, as the
multiple `(1/2) · P̃_0'` of the generator `P̃_0' = 1`. -/
theorem C_half_mem_pSubmodule :
    C (1 / 2 : ℚ) ∈ pSubmodule (Units.mk0 (2 : ℚ) two_ne_zero) := by
  have h0 : habiroPTilde (Units.mk0 (2 : ℚ) two_ne_zero) 0 = 1 := by
    simp [habiroPTilde, habiroPPrime, habiroP, balancedFallingProd]
  have hm := Submodule.smul_mem (pSubmodule (Units.mk0 (2 : ℚ) two_ne_zero))
    (⟨1 / 2, half_mem_qLaurentSubalgebra⟩ : qLaurentSubalgebra (Units.mk0 (2 : ℚ) two_ne_zero))
    (Submodule.subset_span ⟨0, rfl⟩ :
      habiroPTilde (Units.mk0 (2 : ℚ) two_ne_zero) 0 ∈ pSubmodule (Units.mk0 (2 : ℚ) two_ne_zero))
  rw [h0] at hm
  convert hm using 1
  simp [Subalgebra.smul_def, Polynomial.smul_eq_C_mul]

/-- The source's assumption, as we formalise it, fails in Lean at `v = 2` in `ℚ`: `q = v² = 4` is algebraic over `ℤ` (a root
of `T - 4`), so `ℤ[q, q⁻¹]` is not the Laurent polynomial ring in `q`. -/
theorem not_transcendental_q :
    ¬ Transcendental ℤ (((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 2) := by
  intro h
  have he : ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 2 = algebraMap ℤ ℚ 4 := by
    norm_num
  rw [he] at h
  exact h (isAlgebraic_algebraMap 4)

end PSubmoduleWidening.SubmoduleP
