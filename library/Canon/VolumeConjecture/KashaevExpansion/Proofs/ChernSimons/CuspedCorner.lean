/-
A shear times a corner path of two parameters has no cubic density.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedDensity
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SymSquareCosets

/-!
# The model of a gauge at a cusp

In the coordinate of a cusp a gauge is upper triangular and its symmetric square is a shear times
a diagonal matrix in the corner entries.  The corner is joined to the identity by a path in
`SL(2, ℂ)` that depends holomorphically on the diagonal entry, so the product of a shear and such
a corner has cubic density zero for every choice of the two parameters of the corner and of the
parameter of the shear.

## Main definitions

* `VolumeConjecture.Expansion.shearSquare`: the symmetric square of a shear.
* `VolumeConjecture.Expansion.cornerEmbed`: the corner entries of a `3 × 3` matrix.
* `VolumeConjecture.Expansion.cornerPath`: the path from the identity to a diagonal matrix.

## Main results

* `VolumeConjecture.Expansion.cubicDensity_cuspModel_eq_zero`
* `VolumeConjecture.Expansion.symPowerExtension_three_eq_cuspModel`
-/

noncomputable section

open Filter Topology Matrix
open scoped MatrixGroups Matrix.Norms.L2Operator ContDiff

namespace VolumeConjecture.Expansion

/-- The generator of the symmetric squares of the shears. -/
def shearGenerator : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 2; 0, 0, 0]

/-- The symmetric square of the shear by `ν`. -/
def shearSquare (ν : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 + ν • shearGenerator + (ν * ν / 2) • (shearGenerator * shearGenerator)

/-- The entries of the shear. -/
theorem shearSquare_eq (ν : ℂ) : shearSquare ν = !![1, ν, ν ^ 2; 0, 1, 2 * ν; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearSquare, shearGenerator] <;> ring

/-- Shears add. -/
theorem shearSquare_add (ν μ : ℂ) : shearSquare (ν + μ) = shearSquare ν * shearSquare μ := by
  simp only [shearSquare_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- A shear has determinant one. -/
theorem det_shearSquare (ν : ℂ) : (shearSquare ν).det = 1 := by
  simp [shearSquare_eq, det_fin_three]

/-- The inverse of a shear. -/
theorem adjugate_shearSquare (ν : ℂ) : (shearSquare ν).adjugate = shearSquare (-ν) :=
  adjugate_eq_of_mul_eq_one (det_shearSquare ν) <| by
    rw [← shearSquare_add, neg_add_cancel, shearSquare_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The form of a shear along a map is the multiple of the generator. -/
theorem leftLog_shearSquare {ν : ℂ × ℝ → ℂ} {x : ℂ × ℝ} (hν : DifferentiableAt ℝ ν x)
    (v : ℂ × ℝ) :
    leftLog (fun y => shearSquare (ν y)) x v = fderiv ℝ ν x v • shearGenerator := by
  have h : HasFDerivAt (fun y => shearSquare (ν y))
      ((fderiv ℝ ν x).smulRight (shearGenerator + ν x • (shearGenerator * shearGenerator))) x := by
    have h1 := hν.hasFDerivAt
    have h2 := ((h1.smul_const shearGenerator).const_add (1 : Matrix (Fin 3) (Fin 3) ℂ)).add
      (((h1.mul h1).mul_const' (2 : ℂ)⁻¹).smul_const (shearGenerator * shearGenerator))
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · refine ContinuousLinearMap.ext fun w => ?_
      simp [smul_add, smul_smul]
      congr 2
      ring
    · simp [shearSquare, div_eq_mul_inv]
  rw [leftLog, h.fderiv, ContinuousLinearMap.smulRight_apply, adjugate_shearSquare, mul_smul_comm]
  congr 1
  rw [shearSquare]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearGenerator, Matrix.mul_apply, Fin.sum_univ_three]

/-- The corner entries of a `3 × 3` matrix, the middle one being one. -/
def cornerEmbed (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![M 0 0, 0, M 0 1; 0, 1, 0; M 1 0, 0, M 1 1]

/-- The linear part of the corner. -/
def cornerLinear : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => !![M 0 0, 0, M 0 1; 0, 0, 0; M 1 0, 0, M 1 1]
      map_add' := fun M N => by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun c M => by ext i j; fin_cases i <;> fin_cases j <;> simp }

/-- The corner is an affine map. -/
theorem cornerEmbed_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    cornerEmbed M = cornerLinear M + Matrix.single 1 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerEmbed, cornerLinear, Matrix.single]

/-- The corner respects products. -/
theorem cornerEmbed_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    cornerEmbed (M * N) = cornerEmbed M * cornerEmbed N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The corner of the identity. -/
theorem cornerEmbed_one : cornerEmbed 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerEmbed]

/-- The corner keeps the determinant. -/
theorem det_cornerEmbed (M : Matrix (Fin 2) (Fin 2) ℂ) : (cornerEmbed M).det = M.det := by
  simp [cornerEmbed, det_fin_three, det_fin_two]

/-- The inverse of a corner. -/
theorem adjugate_cornerEmbed {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1) :
    (cornerEmbed M).adjugate = cornerEmbed M.adjugate :=
  adjugate_eq_of_mul_eq_one ((det_cornerEmbed M).trans hM) <| by
    rw [← cornerEmbed_mul, adjugate_mul, hM, one_smul, cornerEmbed_one]

/-- The corner is orthogonal to the generator of the shears. -/
theorem trace_shearGenerator_mul_cornerLinear (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (shearGenerator * cornerLinear M).trace = 0 := by
  simp [shearGenerator, cornerLinear, trace_fin_three]

/-- The corner entries respect products. -/
theorem cornerLinear_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    cornerEmbed M * cornerLinear N = cornerLinear (M * N) ∧
      cornerLinear N * cornerEmbed M = cornerLinear (N * M) ∧
      cornerLinear M * cornerLinear N = cornerLinear (M * N) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cornerEmbed, cornerLinear, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-- A transvection is affine in its coefficient. -/
theorem transvection_eq_add_smul (i j : Fin 2) (a : ℂ) :
    transvection i j a = 1 + a • Matrix.single i j 1 := by
  rw [transvection, smul_single, smul_eq_mul, mul_one]

/-- The path of the corner: the identity at `r = 0` and `diag (μ, μ⁻¹)` at `r = 1`. -/
def cornerPath (r μ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  transvection 0 1 (r * μ) * transvection 1 0 (-(r * μ⁻¹)) * transvection 0 1 (r * μ) *
    (transvection 0 1 (-r) * transvection 1 0 r * transvection 0 1 (-r))

/-- The path starts at the identity. -/
theorem cornerPath_zero (μ : ℂ) : cornerPath 0 μ = 1 := by
  simp [cornerPath]

/-- The path ends at the diagonal matrix. -/
theorem cornerPath_one {μ : ℂ} (hμ : μ ≠ 0) : cornerPath 1 μ = !![μ, 0; 0, μ⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerPath, transvection, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two,
      hμ]

/-- The path has determinant one. -/
theorem det_cornerPath (r μ : ℂ) : (cornerPath r μ).det = 1 := by
  simp [cornerPath, transvection, Matrix.det_mul, det_fin_two, Matrix.single]

/-- The path is holomorphic in both parameters. -/
theorem differentiableAt_cornerPath (r : ℂ) {μ : ℂ} (hμ : μ ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => cornerPath p.1 p.2) (r, μ) := by
  simp only [cornerPath, transvection_eq_add_smul]
  fun_prop (disch := exact hμ)

/-- The model of a gauge at a cusp. -/
def cuspModel (ν r μ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  shearSquare ν * cornerEmbed (cornerPath r μ)

/-- The model has determinant one. -/
theorem det_cuspModel (ν r μ : ℂ) : (cuspModel ν r μ).det = 1 := by
  rw [cuspModel, det_mul, det_shearSquare, det_cornerEmbed, det_cornerPath, one_mul]

/-- The model is smooth in its three parameters. -/
theorem contDiffAt_cuspModel {ν r μ : ℂ × ℝ → ℂ} {x : ℂ × ℝ} (hν : ContDiffAt ℝ ∞ ν x)
    (hr : ContDiffAt ℝ ∞ r x) (hμ : ContDiffAt ℝ ∞ μ x) (hμ0 : μ x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => cuspModel (ν y) (r y) (μ y)) x := by
  have hc : ∀ M : ℂ × ℝ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffAt ℝ ∞ M x →
      ContDiffAt ℝ ∞ (fun y => cornerEmbed (M y)) x := fun M hM =>
    (((cornerLinear.restrictScalars ℝ).contDiff.contDiffAt.comp x hM).add
      contDiffAt_const).congr_of_eventuallyEq (Eventually.of_forall fun y => cornerEmbed_eq _)
  unfold cuspModel
  refine ContDiffAt.mul ?_ (hc _ ?_)
  · unfold shearSquare
    fun_prop
  · simp only [cornerPath, transvection_eq_add_smul]
    fun_prop (disch := exact hμ0)

/-- A shift of the shear is a factor on the left. -/
theorem cuspModel_add (w ν r μ : ℂ) :
    cuspModel (w + ν) r μ = shearSquare w * cuspModel ν r μ := by
  rw [cuspModel, cuspModel, shearSquare_add, mul_assoc]

/-- The symmetric square of an upper triangular matrix is the model at `r = 1`. -/
theorem symPowerExtension_three_eq_cuspModel {b : SL(2, ℂ)}
    (hb : (b : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    Ptolemy.symPowerExtension 3 (b : Matrix (Fin 2) (Fin 2) ℂ) =
      cuspModel (b.1 0 1 * b.1 0 0) 1 (b.1 0 0 ^ 2) := by
  have hd : b.1 0 0 * b.1 1 1 = 1 := by
    have := b.2
    rw [det_fin_two, hb, mul_zero, sub_zero] at this
    exact this
  have h0 : b.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have h11 : b.1 1 1 = (b.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hd
  rw [← Ptolemy.coe_symPowerRep, coe_symPowerRep_three, cuspModel, shearSquare_eq,
    cornerPath_one (pow_ne_zero 2 h0), hb, h11]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp

/-- **The model has no cubic density.** -/
theorem cubicDensity_cuspModel_eq_zero {ν r μ : ℂ × ℝ → ℂ} {x : ℂ × ℝ}
    (hν : DifferentiableAt ℝ ν x) (hr : DifferentiableAt ℝ r x) (hμ : DifferentiableAt ℝ μ x)
    (hμ0 : μ x ≠ 0) : cubicDensity (fun y => cuspModel (ν y) (r y) (μ y)) x = 0 := by
  set V := fderiv ℂ (fun p : ℂ × ℂ => cornerPath p.1 p.2) (r x, μ x) with hV
  have hG : HasFDerivAt (fun y => cornerPath (r y) (μ y))
      ((V.restrictScalars ℝ).comp ((fderiv ℝ r x).prod (fderiv ℝ μ x))) x := by
    have h0 : HasFDerivAt (𝕜 := ℝ) (fun p : ℂ × ℂ => cornerPath p.1 p.2) (V.restrictScalars ℝ)
        (r x, μ x) :=
      (differentiableAt_cornerPath (r x) hμ0).hasFDerivAt.restrictScalars ℝ
    exact HasFDerivAt.comp (f := fun y => (r y, μ y)) x h0
      (hr.hasFDerivAt.prodMk hμ.hasFDerivAt)
  set G := cornerPath (r x) (μ x) with hGx
  have hC : HasFDerivAt (fun y => cornerEmbed (cornerPath (r y) (μ y)))
      ((cornerLinear.restrictScalars ℝ).comp
        ((V.restrictScalars ℝ).comp ((fderiv ℝ r x).prod (fderiv ℝ μ x)))) x := by
    refine (((cornerLinear.restrictScalars ℝ).hasFDerivAt.comp x hG).add_const
      (Matrix.single 1 1 1)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact cornerEmbed_eq _
  have hS : DifferentiableAt ℝ (fun y => shearSquare (ν y)) x := by
    unfold shearSquare
    fun_prop
  set P := cornerLinear (G.adjugate * V (1, 0))
  set Q := cornerLinear (G.adjugate * V (0, 1))
  set E := (cornerEmbed G).adjugate * shearGenerator * cornerEmbed G
  have hA : ∀ v, leftLog (fun y => cuspModel (ν y) (r y) (μ y)) x v =
      fderiv ℝ ν x v • E + (fderiv ℝ r x v • P + fderiv ℝ μ x v • Q) := fun v => by
    unfold cuspModel
    rw [leftLog_mul (det_shearSquare _) hC.differentiableAt hS, leftLog_shearSquare hν]
    congr 1
    · rw [mul_smul_comm, smul_mul_assoc]
    · rw [leftLog, hC.fderiv]
      show (cornerEmbed G).adjugate * cornerLinear (V (fderiv ℝ r x v, fderiv ℝ μ x v)) = _
      have hsplit : V (fderiv ℝ r x v, fderiv ℝ μ x v) =
          fderiv ℝ r x v • V (1, 0) + fderiv ℝ μ x v • V (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      rw [hsplit, adjugate_cornerEmbed (det_cornerPath _ _), (cornerLinear_mul _ _).1, mul_add,
        mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul]
  have hEPQ : alternatedTrace E P Q = 0 := by
    rw [alternatedTrace, (cornerLinear_mul _ _).2.2, (cornerLinear_mul _ _).2.2, ← map_sub,
      show ∀ A : Matrix (Fin 3) (Fin 3) ℂ, E * A =
        (cornerEmbed G).adjugate * (shearGenerator * (cornerEmbed G * A)) from fun A => by
          simp only [E, mul_assoc],
      trace_mul_comm, mul_assoc, (cornerLinear_mul _ _).1,
      adjugate_cornerEmbed (det_cornerPath _ _),
      (cornerLinear_mul _ _).2.1]
    exact trace_shearGenerator_mul_cornerLinear _
  rw [cubicDensity, hA, hA, hA, alternatedTrace_linearCombination, hEPQ, mul_zero, mul_zero]

end VolumeConjecture.Expansion

end
