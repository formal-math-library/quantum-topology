/-
The Jacobian of the parametrisation of an ideal tetrahedron by its barycentric coordinates.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellPoint
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.CrossRatio

/-!
# The sign of an ordered ideal tetrahedron

In the weights `(1 - ∑ x, x₀, x₁, x₂)` the point of the weighted sum `H` of four null forms has
the coordinates `(h₀₁ / h₁₁, √(det H) / h₁₁)`.  Their Jacobian is the constant determinant of the
four forms times `-(2 √(det H) h₁₁³)⁻¹`, so its sign is constant on the tetrahedron.  That
determinant is minus the imaginary part of a product of the six determinants of pairs of
vectors, and so has the sign of the imaginary part of the cross ratio.

## Main definitions

* `VolumeConjecture.Expansion.cellChart v`: the parametrisation in the coordinates `(x, y, t)`.
* `VolumeConjecture.Expansion.cellJacobian v`: the determinant of its differential.

## Main results

* `VolumeConjecture.Expansion.cellJacobian_eq`
* `VolumeConjecture.Expansion.cellSign_mul_cellJacobian_pos`
* `VolumeConjecture.Expansion.cellDet_eq_neg_im`
* `VolumeConjecture.Expansion.cellSign_eq_neg_sign_im_crossRatio`
-/

noncomputable section

open Matrix Set
open scoped ComplexConjugate

namespace VolumeConjecture.Expansion

open Canon.IdealTetrahedron
open Canon.UpperHalfSpace3 (formCoords coordForm coordForm_formCoords)

/-- The point of an ideal tetrahedron with the weights `(1 - ∑ x, x₀, x₁, x₂)`, in the
coordinates `(x, y, t)`. -/
def cellChart (v : Fin 4 → Fin 2 → ℂ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(cellCoords v (Fin.cons (1 - ∑ j, x j) x)).1.re,
    (cellCoords v (Fin.cons (1 - ∑ j, x j) x)).1.im,
    (cellCoords v (Fin.cons (1 - ∑ j, x j) x)).2]

/-- The Jacobian determinant of the parametrisation. -/
def cellJacobian (v : Fin 4 → Fin 2 → ℂ) (x : Fin 3 → ℝ) : ℝ :=
  (fderiv ℝ (cellChart v) x).det

/-- The point `(x, y, t)` of a positive Hermitian form given by its four coordinates. -/
def formChart (X : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![X 2 / X 1, X 3 / X 1, √(X 0 * X 1 - X 2 ^ 2 - X 3 ^ 2) / X 1]

/-- The derivative of `formChart X` along `u`. -/
def formChartDeriv (X u : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![(u 2 * X 1 - X 2 * u 1) / X 1 ^ 2, (u 3 * X 1 - X 3 * u 1) / X 1 ^ 2,
    ((u 0 * X 1 + X 0 * u 1 - 2 * X 2 * u 2 - 2 * X 3 * u 3) /
          (2 * √(X 0 * X 1 - X 2 ^ 2 - X 3 ^ 2)) * X 1 -
        √(X 0 * X 1 - X 2 ^ 2 - X 3 ^ 2) * u 1) / X 1 ^ 2]

/-- The derivative of the chart along a line. -/
theorem hasDerivAt_formChart {X : Fin 4 → ℝ} (h1 : X 1 ≠ 0)
    (hD : X 0 * X 1 - X 2 ^ 2 - X 3 ^ 2 ≠ 0) (u : Fin 4 → ℝ) :
    HasDerivAt (fun s : ℝ => formChart (X + s • u)) (formChartDeriv X u) 0 := by
  have hl : ∀ k, HasDerivAt (fun s : ℝ => (X + s • u) k) (u k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u k)).const_add (X k)
  have hq := (((hl 0).mul (hl 1)).sub ((hl 2).pow 2)).sub ((hl 3).pow 2)
  have hs := hq.sqrt (by simpa using hD)
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((hl 2).div (hl 1) (by simpa using h1)).congr_deriv (by simp [formChartDeriv])
  · exact ((hl 3).div (hl 1) (by simpa using h1)).congr_deriv (by simp [formChartDeriv])
  · refine (hs.div (hl 1) (by simpa using h1)).congr_deriv ?_
    simp [formChartDeriv]

/-- The differential of the chart on three vectors is the determinant of the four vectors with
the point, times `-(2 s c³)⁻¹`. -/
theorem det_formChartDeriv {X : Fin 4 → ℝ} (h1 : X 1 ≠ 0)
    (hD : 0 < X 0 * X 1 - X 2 ^ 2 - X 3 ^ 2) (u₀ u₁ u₂ : Fin 4 → ℝ) :
    (Matrix.of fun i j => formChartDeriv X (![u₀, u₁, u₂] j) i).det =
      -(Matrix.of ![X, u₀, u₁, u₂]).det /
        (2 * √(X 0 * X 1 - X 2 ^ 2 - X 3 ^ 2) * X 1 ^ 3) := by
  set s := √(X 0 * X 1 - X 2 ^ 2 - X 3 ^ 2) with hsdef
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have hs2 : s ^ 2 = X 0 * X 1 - X 2 ^ 2 - X 3 ^ 2 := Real.sq_sqrt hD.le
  rw [det_fin_three, det_succ_row_zero (A := Matrix.of ![X, u₀, u₁, u₂])]
  simp [Fin.sum_univ_succ, Fin.succAbove, det_fin_three, formChartDeriv, ← hsdef]
  field_simp
  grind

/-- The weighted sum of the null forms, in coordinates. -/
theorem formCoords_nullSum (v : Fin 4 → Fin 2 → ℂ) (u : Fin 4 → ℝ) :
    formCoords (nullSum v u) = ∑ k, u k • formCoords (nullForm (v k)) := by
  funext q
  fin_cases q <;>
    simp [formCoords, nullSum_apply, nullForm_apply, Finset.sum_apply, Complex.re_sum,
      Complex.im_sum]

/-- The determinant of a Hermitian form in its coordinates. -/
theorem det_re_eq_formCoords {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    M.det.re = formCoords M 0 * formCoords M 1 - formCoords M 2 ^ 2 - formCoords M 3 ^ 2 := by
  conv_lhs => rw [← coordForm_formCoords hM]
  simp [coordForm, det_fin_two]
  ring

variable {v : Fin 4 → Fin 2 → ℂ} {x : Fin 3 → ℝ}

/-- **The Jacobian of the parametrisation.** -/
theorem cellJacobian_eq (hx : Fin.cons (1 - ∑ j, x j) x ∈ cellDomain v) :
    cellJacobian v x = -cellDet v /
      (2 * √(nullSum v (Fin.cons (1 - ∑ j, x j) x)).det.re *
        (nullSum v (Fin.cons (1 - ∑ j, x j) x) 1 1).re ^ 3) := by
  set w : Fin 4 → Fin 4 → ℝ := fun k => formCoords (nullForm (v k)) with hw
  set q : (Fin 3 → ℝ) → Fin 4 → ℝ := fun y => ∑ k, (Fin.cons (1 - ∑ j, y j) y : Fin 4 → ℝ) k • w k
    with hq
  have hqv : ∀ y, q y = formCoords (nullSum v (Fin.cons (1 - ∑ j, y j) y)) := fun y =>
    (formCoords_nullSum v _).symm
  have hchart : ∀ y, cellChart v y = formChart (q y) := fun y => by
    rw [hqv, cellChart, formChart, cellCoords, det_re_eq_formCoords (isHermitian_nullSum _ _)]
    simp [formCoords]
  have hq' : ∀ y, q y = w 0 + ∑ j, y j • (w j.succ - w 0) := fun y => by
    simp only [hq, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, sub_smul, one_smul,
      Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  have h11 : (nullSum v (Fin.cons (1 - ∑ j, x j) x) 1 1).re = q x 1 := by
    rw [hqv]; rfl
  have hdet : (nullSum v (Fin.cons (1 - ∑ j, x j) x)).det.re =
      q x 0 * q x 1 - q x 2 ^ 2 - q x 3 ^ 2 := by
    rw [hqv, det_re_eq_formCoords (isHermitian_nullSum _ _)]
  have hX1 : q x 1 ≠ 0 := h11 ▸ hx.1.ne'
  have hXD : 0 < q x 0 * q x 1 - q x 2 ^ 2 - q x 3 ^ 2 := hdet ▸ hx.2
  have hdiff : DifferentiableAt ℝ (cellChart v) x := by
    rw [funext hchart]
    refine differentiableAt_pi.2 fun i => ?_
    have hqd : ∀ k, DifferentiableAt ℝ (fun y => q y k) x := fun k => by
      simp only [hq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      fun_prop
    fin_cases i <;> simp [formChart] <;> fun_prop (disch := first | exact hX1 | exact hXD.ne')
  have hline : ∀ j, fderiv ℝ (cellChart v) x (Pi.single j 1) =
      formChartDeriv (q x) (w j.succ - w 0) := fun j => by
    refine (hdiff.hasFDerivAt.hasLineDerivAt (Pi.single j 1)).unique ?_
    rw [HasLineDerivAt]
    refine (hasDerivAt_formChart hX1 hXD.ne' _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [hchart]
    congr 1
    simp [hq', Pi.single_apply, add_smul, Finset.sum_add_distrib, ite_smul, add_assoc]
  rw [cellJacobian, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    show LinearMap.toMatrix' (fderiv ℝ (cellChart v) x : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) =
      Matrix.of fun i j => formChartDeriv (q x) (![w 1 - w 0, w 2 - w 0, w 3 - w 0] j) i by
      ext i j
      rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, hline]
      fin_cases j <;> rfl,
    det_formChartDeriv hX1 hXD, h11, hdet]
  congr 2
  have hA : (Matrix.of ![q x, w 1 - w 0, w 2 - w 0, w 3 - w 0]) =
      !![1 - ∑ j, x j, x 0, x 1, x 2; -1, 1, 0, 0; -1, 0, 1, 0; -1, 0, 0, 1] * Matrix.of w := by
    ext i k
    fin_cases i <;>
      simp [Matrix.mul_apply, hq, Fin.sum_univ_succ, sub_eq_neg_add]
  rw [hA, det_mul, cellDet, hw]
  have hone : !![1 - ∑ j, x j, x 0, x 1, x 2; -1, 1, 0, 0; -1, 0, 1, 0; -1, 0, 0, 1].det = 1 := by
    simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [hone, one_mul]

/-- The sign makes the Jacobian positive. -/
theorem cellSign_mul_cellJacobian_pos (hx : Fin.cons (1 - ∑ j, x j) x ∈ cellDomain v)
    (hv : cellDet v ≠ 0) : 0 < (cellSign v : ℝ) * cellJacobian v x := by
  have hpos : 0 < 2 * √(nullSum v (Fin.cons (1 - ∑ j, x j) x)).det.re *
      (nullSum v (Fin.cons (1 - ∑ j, x j) x) 1 1).re ^ 3 :=
    mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hx.2)) (pow_pos hx.1 3)
  rw [cellJacobian_eq hx, cellSign]
  split_ifs with h
  · simpa [neg_div] using div_pos h hpos
  · simpa using div_pos (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hv)) hpos

/-- Independent null forms have non-zero determinant. -/
theorem cellDet_ne_zero (hv : IsIndependent v) : cellDet v ≠ 0 := fun h => by
  obtain ⟨c, hc, h0⟩ := exists_vecMul_eq_zero_iff.2 h
  refine hc ?_
  have hsum : formCoords (nullSum v c) = 0 := by
    rw [formCoords_nullSum, ← h0]
    funext q
    simp [vecMul, dotProduct, Finset.sum_apply]
  rw [← coord_nullSum hv c, ← coordForm_formCoords (isHermitian_nullSum v c), hsum,
    show coordForm 0 = 0 by ext a b; fin_cases a <;> fin_cases b <;> simp [coordForm] <;> rfl,
    map_zero]

/-- **The determinant of the four null forms in the determinants of the pairs of vectors.** -/
theorem cellDet_eq_neg_im (v : Fin 4 → Fin 2 → ℂ) :
    cellDet v = -(vecDet (v 0) (v 3) * vecDet (v 1) (v 2) *
      conj (vecDet (v 0) (v 2) * vecDet (v 1) (v 3))).im := by
  simp [cellDet, det_succ_row_zero, Fin.sum_univ_succ, formCoords, nullForm_apply, Fin.succAbove,
    vecDet]
  ring

/-- The determinant is a positive multiple of the imaginary part of the cross ratio. -/
theorem sign_cellDet (hv : IsIndependent v) :
    SignType.sign (cellDet v) =
      SignType.sign (crossRatio (v 0) (v 1) (v 2) (v 3)).im := by
  have hd : ∀ {k l : Fin 4}, k ≠ l → vecDet (v k) (v l) ≠ 0 := vecDet_ne_zero hv
  set P := vecDet (v 0) (v 3) * vecDet (v 1) (v 2) with hP
  have hP0 : P ≠ 0 := mul_ne_zero (hd (by decide)) (hd (by decide))
  have e : (crossRatio (v 0) (v 1) (v 2) (v 3)).im = cellDet v / Complex.normSq P := by
    rw [cellDet_eq_neg_im, crossRatio, mul_comm (vecDet (v 1) (v 2)), ← hP, Complex.div_im,
      Complex.mul_im P, Complex.conj_re, Complex.conj_im]
    ring
  rw [e, div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 (Complex.normSq_pos.2 hP0)), mul_one]

/-- The sign of the ordered tetrahedron is opposite to that of the imaginary part of its cross
ratio. -/
theorem cellSign_eq_neg_sign_im_crossRatio (hv : IsIndependent v) :
    cellSign v = -((SignType.sign (crossRatio (v 0) (v 1) (v 2) (v 3)).im : SignType) : ℤ) := by
  rw [← sign_cellDet hv, cellSign]
  rcases lt_or_gt_of_ne (cellDet_ne_zero hv) with h | h
  · rw [if_neg h.not_gt, sign_neg h]; decide
  · rw [if_pos h, sign_pos h]; decide

end VolumeConjecture.Expansion

end
