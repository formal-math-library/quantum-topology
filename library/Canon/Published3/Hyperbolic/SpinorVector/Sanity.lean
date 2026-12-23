/-
Tests for the null vector of a spinor.
-/
import Canon.Published3.Hyperbolic.LightCone.Sanity
import Canon.Published3.Hyperbolic.SpinorVector

/-!
# Tests for the null vector of a spinor

* The vectors of the spinors other than zero are the vectors of the light cone, and two spinors have
  the same vector exactly when they differ by a phase.
* The Hermitian matrix of the vector is twice the product of the spinor with its conjugate. The
  point at infinity on its ray is the quotient of the two components.
* A matrix of `SL(2, ℂ)` acts on spinors and vectors alike, and the vector of a horoball is that of
  the first column of its matrix.
-/

namespace Published3.HyperboloidModel.SpinorTests

open Complex ComplexConjugate Matrix Hyperboloid
open scoped MatrixGroups OnePoint

/-- The vectors of the spinors `(1, 0)`, `(0, 1)`, `(1, 1)` and `(1, i)`. -/
theorem spinorVector_values : spinorVector 1 0 = ![1, 0, 0, 1] ∧ spinorVector 0 1 = ![1, 0, 0, -1] ∧
    spinorVector 1 1 = ![2, 2, 0, 0] ∧ spinorVector 1 I = ![2, 0, -2, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> norm_num [spinorVector]

/-- The vector of a spinor other than zero lies on the light cone. -/
theorem spinorVector_mem_lightCone (u w : ℂ) (h : u ≠ 0 ∨ w ≠ 0) :
    spinorVector u w ∈ lightCone 3 := by
  refine ⟨?_, ?_⟩
  · rw [minkowskiForm_four]
    simp [spinorVector, normSq_apply]
    ring
  · rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (normSq_pos.2 h) (normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.2 h)

/-- The Hermitian matrix of the vector of a spinor is twice the product of the column `(u, w)` with
its conjugate row. -/
theorem hermitian_spinorVector (u w : ℂ) : (hermitian (spinorVector u w)).1 =
    (2 : ℂ) • !![u * conj u, u * conj w; w * conj u, w * conj w] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hermitian, spinorVector, normSq_apply] <;> ring

/-- The vector of a horoball is the vector of the first column of its matrix. -/
theorem horoballVector_eq_spinorVector (g : SL(2, ℂ)) :
    horoballVector g = spinorVector (g 0 0) (g 1 0) :=
  rfl

/-- Every vector of the light cone is the vector of a spinor. -/
theorem exists_spinorVector_eq (v : lightCone 3) : ∃ u w, spinorVector u w = v.1 :=
  let ⟨g, hg⟩ := LightConeSanity.exists_horoballVector_eq v
  ⟨g 0 0, g 1 0, hg⟩

/-- Two spinors have the same vector exactly when they differ by a phase. -/
theorem spinorVector_eq_iff (u w u' w' : ℂ) : spinorVector u w = spinorVector u' w' ↔
    ∃ c : ℂ, ‖c‖ = 1 ∧ u' = c * u ∧ w' = c * w := by
  have hn (c : ℂ) : ‖c‖ = 1 ↔ normSq c = 1 := by
    rw [normSq_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero]
  constructor
  · intro h
    have h0 : normSq u + normSq w = normSq u' + normSq w' := congrFun h 0
    have h3 : normSq u - normSq w = normSq u' - normSq w' := congrFun h 3
    have hu : normSq u' = normSq u := by linarith
    have hw : normSq w' = normSq w := by linarith
    have huw : u * conj w = u' * conj w' := by
      have h1 : 2 * (u * conj w).re = 2 * (u' * conj w').re := congrFun h 1
      have h2 : 2 * (u * conj w).im = 2 * (u' * conj w').im := congrFun h 2
      exact Complex.ext (by linarith) (by linarith)
    by_cases hu0 : u = 0
    · have hu' : u' = 0 := normSq_eq_zero.1 (by rw [hu, hu0, map_zero])
      by_cases hw0 : w = 0
      · exact ⟨1, norm_one, by rw [hu', hu0, mul_zero],
          by rw [hw0, mul_zero, normSq_eq_zero.1 (hw.trans (by rw [hw0, map_zero]))]⟩
      · refine ⟨w' / w, (hn _).2 ?_, by rw [hu', hu0, mul_zero], (div_mul_cancel₀ _ hw0).symm⟩
        rw [normSq_div, hw, div_self (normSq_pos.2 hw0).ne']
    · have hc : normSq (u' / u) = 1 := by rw [normSq_div, hu, div_self (normSq_pos.2 hu0).ne']
      refine ⟨u' / u, (hn _).2 hc, (div_mul_cancel₀ _ hu0).symm, ?_⟩
      have h1 : conj w = u' / u * conj w' := by
        rw [div_mul_eq_mul_div, ← huw, mul_div_cancel_left₀ _ hu0]
      have h2 : w = conj (u' / u) * w' := by
        have := congrArg conj h1
        simpa using this
      rw [h2, ← mul_assoc, mul_conj, hc, ofReal_one, one_mul]
  · rintro ⟨c, hc, rfl, rfl⟩
    have h1 : c * u * conj (c * w) = u * conj w := by
      rw [map_mul, mul_mul_mul_comm, mul_conj, (hn c).1 hc, ofReal_one, one_mul]
    rw [spinorVector, spinorVector, h1, normSq_mul, normSq_mul, (hn c).1 hc, one_mul, one_mul]

/-- The point at infinity on the ray of the vector is the quotient of the components. -/
theorem idealPoint_spinorVector (u w : ℂ) (hw : w ≠ 0) :
    idealPoint ⟨spinorVector u w, spinorVector_mem_lightCone u w (.inr hw)⟩ =
      ((u / w : ℂ) : OnePoint ℂ) := by
  have hn := (normSq_pos.2 hw).ne'
  have h : normSq u + normSq w - (normSq u - normSq w) = 2 * normSq w := by ring
  have e : normSq u + normSq w ≠ normSq u - normSq w := fun e => hn (by linarith)
  rw [idealPoint, if_neg (by simpa [spinorVector] using e)]
  refine congrArg _ (Complex.ext ?_ ?_)
  · simp [spinorVector, h, div_re]
    field_simp
  · simp [spinorVector, h, div_im]
    field_simp
    ring

/-- The isometry of a matrix of `SL(2, ℂ)` carries the vector of a spinor to the vector of its
image. -/
theorem lorentzAction_spinorVector (g : SL(2, ℂ)) (u w : ℂ) :
    (lorentzAction (Hyperbolic.moebius g)).1.1 *ᵥ spinorVector u w =
      spinorVector (g 0 0 * u + g 0 1 * w) (g 1 0 * u + g 1 1 * w) := by
  refine hermitian.injective (Subtype.ext ?_)
  rw [LorentzActionSanity.hermitian_lorentzAction_moebius, hermitian_spinorVector,
    hermitian_spinorVector]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;> ring

end Published3.HyperboloidModel.SpinorTests
