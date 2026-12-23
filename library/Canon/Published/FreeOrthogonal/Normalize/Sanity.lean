import Canon.Published.FreeOrthogonal.Normalize
import Mathlib.Tactic.FieldSimp

/-!
# Sanity checks for the normalised parameter

The normalised parameter of `F` with `F F̄ = c` is a normalised parameter with the constant
`c / Tr (F* F)`.  For `SU_q(2)` this constant is `-1 / (q + q⁻¹)`.
-/

namespace Published.FreeOrthogonal

open Matrix

variable {n : ℕ} [NeZero n]

/-- The vector of the normalised parameter has norm `1`. -/
theorem trace_normalize (F : GL (Fin n) ℂ) :
    ((normalize F).1ᴴ * (normalize F).1).trace = 1 := by
  have ht := Complex.pos_iff.1 (trace_conjTranspose_mul_self_pos F)
  rw [coe_normalize, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    star_trivial, ← mul_inv, Real.mul_self_sqrt ht.1.le]
  refine Complex.ext ?_ ?_
  · simp [ht.1.ne']
  · simp [← ht.2]

/-- The constant of the normalised parameter. -/
theorem isNormalizedParameter_normalize_iff {F : GL (Fin n) ℂ} {c β : ℝ}
    (hF : IsAdmissibleParameter F c) :
    IsNormalizedParameter (normalize F) β ↔ β = c / (F.1ᴴ * F.1).trace.re := by
  have ht := Complex.pos_iff.1 (trace_conjTranspose_mul_self_pos F)
  have h : (normalize F).1 * (normalize F).1.map star =
      ((c / (F.1ᴴ * F.1).trace.re : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have hs (r : ℝ) : (r • F.1).map star = r • F.1.map star := by
      ext i j
      simp
    rw [coe_normalize, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt ht.1.le, hF, div_eq_inv_mul, Complex.ofReal_mul, mul_smul]
    exact (Complex.coe_smul _ _).symm
  refine ⟨fun hβ => ?_, fun hβ => ⟨hβ ▸ h, trace_normalize F⟩⟩
  have h0 := congrFun (congrFun (hβ.1.symm.trans h) 0) 0
  exact Complex.ofReal_injective (by simpa using h0)

/-- The vector of the normalised parameter. -/
theorem cup_normalize (F : GL (Fin n) ℂ) :
    cup (normalize F).1 = ((√(F.1ᴴ * F.1).trace.re)⁻¹ : ℂ) • cup F.1 := by
  rw [coe_normalize, cup, cup, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (c : ℂ) (x y : Fin n → ℂ) :
      PiTensorProduct.tprod ℂ ![x, c • y] = c • PiTensorProduct.tprod ℂ ![x, y] := by
    have hu (z : Fin n → ℂ) : Function.update ![x, y] 1 z = ![x, z] := by
      ext i
      fin_cases i <;> rfl
    simpa only [hu] using (PiTensorProduct.tprod ℂ).map_update_smul ![x, y] 1 c y
  rw [← h, ← smul_mulVec, ← Complex.ofReal_inv, Complex.coe_smul]

theorem normalize_normalize (F : GL (Fin n) ℂ) : normalize (normalize F) = normalize F :=
  Units.ext (by rw [coe_normalize, trace_normalize]; simp)

/-- The parameter of `SU_q(2)`. -/
theorem isNormalizedParameter_normalize_suq {q : ℝ} (hq : q ≠ 0) {F : GL (Fin 2) ℂ}
    (hF : F.1 = !![0, 1; -(q : ℂ)⁻¹, 0]) :
    IsNormalizedParameter (normalize F) (-1 / (q + q⁻¹)) := by
  have hc : IsAdmissibleParameter F (-q⁻¹) := by
    rw [IsAdmissibleParameter, hF]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine (isNormalizedParameter_normalize_iff hc).2 ?_
  rw [hF]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

end Published.FreeOrthogonal
