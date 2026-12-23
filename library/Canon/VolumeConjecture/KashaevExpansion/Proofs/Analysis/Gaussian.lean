import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Complex Gaussian integrals in several variables

Let `A` be a complex symmetric matrix whose real part is positive definite.  A change of real
variables makes the real part the identity and the imaginary part diagonal, so the integral of
`exp (-xᵀ A x)` is a product of Gaussian integrals in one variable.

## Main results

* `VolumeConjecture.Expansion.integral_exp_neg_quadratic_ne_zero`: the integral is not zero.
-/

noncomputable section

open Matrix MeasureTheory Complex
open scoped Real

namespace VolumeConjecture.Expansion

variable {ι : Type*} [Fintype ι]

/-- A symmetric real matrix is diagonal in an orthonormal basis. -/
theorem exists_orthogonal_diagonal [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    ∃ V : Matrix ι ι ℝ, Vᵀ * V = 1 ∧ Vᵀ * S * V = diagonal hS.eigenvalues := by
  refine ⟨hS.eigenvectorUnitary, ?_, ?_⟩
  · simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hS.eigenvectorUnitary
  · simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hS.conjStarAlgAut_star_eigenvectorUnitary

/-- A positive definite and a symmetric real matrix are simultaneously diagonal in some basis. -/
theorem exists_congr_one_and_diagonal [DecidableEq ι] {M B : Matrix ι ι ℝ} (hM : M.PosDef)
    (hB : B.IsHermitian) :
    ∃ (P : Matrix ι ι ℝ) (d : ι → ℝ), P.det ≠ 0 ∧ Pᵀ * M * P = 1 ∧
      Pᵀ * B * P = diagonal d := by
  obtain ⟨U, -, hMU⟩ := exists_orthogonal_diagonal hM.1
  have hpos := hM.eigenvalues_pos
  generalize hM.1.eigenvalues = e at hMU hpos
  set D : Matrix ι ι ℝ := diagonal fun i => (Real.sqrt (e i))⁻¹ with hD
  have hQ : (U * D)ᵀ * M * (U * D) = 1 := by
    have : (U * D)ᵀ * M * (U * D) = D * (Uᵀ * M * U) * D := by
      simp only [hD, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [this, hMU, hD, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have := Real.mul_self_sqrt (hpos i).le
    have := (Real.sqrt_pos.2 (hpos i)).ne'
    field_simp
    linarith
  have hB' : ((U * D)ᵀ * B * (U * D)).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial (U * D)]
    exact isHermitian_conjTranspose_mul_mul (U * D) hB
  obtain ⟨V, hVV, hBV⟩ := exists_orthogonal_diagonal hB'
  refine ⟨U * D * V, hB'.eigenvalues, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Matrix.det (show (U * D * V)ᵀ * M * (U * D * V) = 1 by
      rw [transpose_mul]
      calc Vᵀ * (U * D)ᵀ * M * (U * D * V) = Vᵀ * ((U * D)ᵀ * M * (U * D)) * V := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQ, Matrix.mul_one, hVV])
    simp [det_mul, h] at this
  · rw [transpose_mul]
    calc Vᵀ * (U * D)ᵀ * M * (U * D * V) = Vᵀ * ((U * D)ᵀ * M * (U * D)) * V := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ, Matrix.mul_one, hVV]
  · rw [transpose_mul, ← hBV]
    simp only [Matrix.mul_assoc]

variable {A : Matrix ι ι ℂ}

/-- The double sum as a product of matrices. -/
theorem quadratic_eq_dotProduct (A : Matrix ι ι ℂ) (x : ι → ℝ) :
    ∑ i, ∑ j, A i j * x i * x j = (ofReal ∘ x) ⬝ᵥ (A *ᵥ (ofReal ∘ x)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A symmetric matrix with positive definite real part is diagonal in some real basis, with
entries of real part `1`. -/
theorem exists_congr_diagonal [DecidableEq ι] (hA : A.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < (∑ i, ∑ j, A i j * x i * x j).re) :
    ∃ (P : Matrix ι ι ℝ) (d : ι → ℝ), P.det ≠ 0 ∧
      (P.map ofReal)ᵀ * A * P.map ofReal = diagonal fun i => 1 + d i * I := by
  have hM : (A.map re).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (IsHermitian.ext fun i j => by simp [hA.apply i j]) fun x hx => ?_
    refine (hpos x hx).trans_eq ?_
    simp [dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm]
  obtain ⟨P, d, hP, h1, h2⟩ := exists_congr_one_and_diagonal hM
    (B := A.map im) (IsHermitian.ext fun i j => by simp [hA.apply i j])
  refine ⟨P, d, hP, ?_⟩
  ext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  simp only [mul_apply, transpose_apply, map_apply, Finset.sum_mul] at e1 e2
  apply Complex.ext
  · simp only [mul_apply, transpose_apply, map_apply, Finset.sum_mul, re_sum, re_ofReal_mul,
      re_mul_ofReal]
    rw [e1]
    rcases eq_or_ne i j with rfl | h <;> simp_all
  · simp only [mul_apply, transpose_apply, map_apply, Finset.sum_mul, im_sum, im_ofReal_mul,
      im_mul_ofReal]
    rw [e2]
    rcases eq_or_ne i j with rfl | h <;> simp_all

/-- The substitution `x = P y` in the Gaussian integrand. -/
theorem exp_neg_quadratic_comp [DecidableEq ι] {P : Matrix ι ι ℝ} {d : ι → ℝ}
    (h : (P.map ofReal)ᵀ * A * P.map ofReal = diagonal fun i => 1 + d i * I) (y : ι → ℝ) :
    exp (-∑ i, ∑ j, A i j * (P *ᵥ y) i * (P *ᵥ y) j) =
      ∏ i, exp (-(1 + d i * I) * (y i : ℂ) ^ 2) := by
  have e : (ofReal ∘ (P *ᵥ y)) = P.map ofReal *ᵥ (ofReal ∘ y) := by
    funext i
    exact RingHom.map_mulVec ofRealHom P y i
  rw [quadratic_eq_dotProduct, e, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, h, ← exp_sum]
  congr 1
  simp only [dotProduct, mulVec_diagonal, Function.comp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The pushforward of the volume by an invertible matrix. -/
theorem map_mulVec_volume [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.det ≠ 0) :
    Measure.map (fun y => P *ᵥ y) volume = ENNReal.ofReal |P.det⁻¹| • volume := by
  rw [← Real.map_matrix_volume_pi_eq_smul_volume_pi hP]
  rfl

/-- The Gaussian integral as a product of integrals in one variable. -/
theorem integral_exp_neg_quadratic_eq [DecidableEq ι] {P : Matrix ι ι ℝ} {d : ι → ℝ}
    (hP : P.det ≠ 0)
    (h : (P.map ofReal)ᵀ * A * P.map ofReal = diagonal fun i => 1 + d i * I) :
    ∫ x : ι → ℝ, exp (-∑ i, ∑ j, A i j * x i * x j) =
      (|P.det| : ℝ) * ∏ i, (π / (1 + d i * I)) ^ (1 / 2 : ℂ) := by
  have hc : Continuous fun x : ι → ℝ => exp (-∑ i, ∑ j, A i j * x i * x j) := by fun_prop
  have e := integral_map (f := fun x : ι → ℝ => exp (-∑ i, ∑ j, A i j * x i * x j))
    (φ := fun y => P *ᵥ y) (μ := volume) (by fun_prop) hc.aestronglyMeasurable
  rw [map_mulVec_volume hP, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at e
  simp_rw [exp_neg_quadratic_comp h] at e
  rw [integral_fintype_prod_volume_eq_prod
    fun i (t : ℝ) => exp (-(1 + d i * I) * (t : ℂ) ^ 2)] at e
  rw [Finset.prod_congr rfl fun i _ =>
    integral_gaussian_complex (b := 1 + d i * I) (by simp)] at e
  rw [← e, Complex.real_smul, ← mul_assoc, ← ofReal_mul, abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.2 hP), ofReal_one, one_mul]

/-- The Gaussian integral of a complex symmetric matrix with positive definite real part is not
zero. -/
theorem integral_exp_neg_quadratic_ne_zero (hA : A.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < (∑ i, ∑ j, A i j * x i * x j).re) :
    ∫ x : ι → ℝ, exp (-∑ i, ∑ j, A i j * x i * x j) ≠ 0 := by
  classical
  obtain ⟨P, d, hP, h⟩ := exists_congr_diagonal hA hpos
  rw [integral_exp_neg_quadratic_eq hP h]
  refine mul_ne_zero (ofReal_ne_zero.2 (abs_ne_zero.2 hP)) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  have : (1 + d i * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  rw [Ne, cpow_eq_zero_iff]
  simp [this, Real.pi_ne_zero]

end VolumeConjecture.Expansion

end
