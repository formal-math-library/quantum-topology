/-
The two solid tori of the three-sphere read from cylinders.
-/
import Canon.DGGPR.Proofs.Local.ColumnCores
import Canon.Lemmas.FurtherTheory.SMoveTorus.Band
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The solid tori of the three-sphere

Space is read as the universal cover of the open solid torus `z₂ ≠ 0` of the 3-sphere in `ℂ²`:
the first two coordinates give `z₁ / |z₂|` and the third, `s`, gives the angle `arsinh s` of `z₂`
scaled so that the interval `[-√3, √3]` is one turn.  The cylinder over the unit disc of height
`2 √3` covers the solid torus `|z₁| ≤ |z₂|`.  The isometry `(z₁, z₂) ↦ (conj z₂, z₁)`, which
reverses orientation, carries it to the other solid torus.

## Main definitions

* `BordismPresentation.ModularFunctor.solidPoint`: the map of space into the sphere.
* `BordismPresentation.ModularFunctor.solidCylinder`, `sidePoint`: the cylinder over the first
  solid torus and its side in the coordinates of the band.
* `BordismPresentation.ModularFunctor.swapTori`: the exchange of the two solid tori.

## Main results

* `BordismPresentation.ModularFunctor.solidPoint_eq_iff`.
* `BordismPresentation.ModularFunctor.isLocalDiffeomorphAt_solidPoint`, `preservesAt_solidPoint`.
-/

open scoped Manifold ContDiff
open Set Function Metric RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The turns of the circle below a height of the cylinder. -/
def bandHeight (s : ℝ) : ℝ :=
  Real.arsinh s / bandWidth

theorem contDiff_bandHeight : ContDiff ℝ ∞ bandHeight :=
  Real.contDiff_arsinh.div_const _

theorem strictMono_bandHeight : StrictMono bandHeight := fun _ _ h =>
  div_lt_div_of_pos_right (Real.arsinh_strictMono h) bandWidth_pos

theorem deriv_bandHeight_pos (s : ℝ) : 0 < deriv bandHeight s := by
  have h : HasDerivAt bandHeight ((√(1 + s ^ 2))⁻¹ / bandWidth) s :=
    (Real.hasDerivAt_arsinh s).div_const _
  rw [h.deriv]
  have := bandWidth_pos
  positivity

@[simp]
theorem bandHeight_neg (s : ℝ) : bandHeight (-s) = -bandHeight s := by
  simp [bandHeight, neg_div]

/-- The upper end of the cylinder is half a turn up. -/
theorem bandHeight_sqrt_three : bandHeight √3 = 1 / 2 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hexp : Real.exp (bandWidth / 2) = 2 + √3 := by
    rw [show bandWidth / 2 = 1 / 2 * bandWidth by ring, exp_half_bandWidth, bandRadius,
      inv_eq_of_mul_eq_one_right]
    nlinarith
  rw [bandHeight, Real.arsinh, show (1 : ℝ) + √3 ^ 2 = 2 ^ 2 by rw [h3]; norm_num,
    Real.sqrt_sq zero_le_two, add_comm, ← hexp, Real.log_exp,
      div_div_cancel_left' bandWidth_pos.ne']
  norm_num

/-- The cylinder over the first solid torus. -/
def solidCylinder : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 ≤ 1 ∧ |p.2.2| ≤ √3}

/-- The point at the radius `r` over the point `y` of the coordinates of the band: the real part
gives the turns of `z₂`, the imaginary part those of `conj z₁`. -/
def sidePoint (r : ℝ) (y : ℂ) : ℝ × ℝ × ℝ :=
  (r * Real.cos (2 * Real.pi * y.im), -(r * Real.sin (2 * Real.pi * y.im)),
    Real.sinh (bandWidth * y.re))

/-- The length of the vector `(a, b, e)`, `e` on the unit circle. -/
def solidScale (p : ℝ × ℝ × ℝ) : ℝ :=
  √(1 + p.1 ^ 2 + p.2.1 ^ 2)

theorem solidScale_pos (p : ℝ × ℝ × ℝ) : 0 < solidScale p :=
  Real.sqrt_pos.2 (by positivity)

/-- The angle of the second coordinate over a point of space. -/
def solidAngle (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * Real.pi * bandHeight p.2.2

/-- The direction of the point of the sphere over a point of space. -/
def solidDir (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p.1, p.2.1, Real.cos (solidAngle p), Real.sin (solidAngle p)]

/-- The point of the sphere over a point of space. -/
def solidPoint (p : ℝ × ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨(solidScale p)⁻¹ • solidDir p, by
    have hn : ‖solidDir p‖ = solidScale p := by
      rw [EuclideanSpace.norm_eq, solidScale, Fin.sum_univ_four]
      congr 1
      simp [solidDir]
      linear_combination Real.cos_sq_add_sin_sq (solidAngle p)
    rw [mem_sphere_zero_iff_norm, norm_smul, hn, norm_inv, Real.norm_eq_abs,
      abs_of_pos (solidScale_pos p), inv_mul_cancel₀ (solidScale_pos p).ne']⟩

theorem coe_solidPoint (p : ℝ × ℝ × ℝ) :
    (solidPoint p : EuclideanSpace ℝ (Fin 4)) = (solidScale p)⁻¹ • solidDir p :=
  rfl

theorem contDiff_solidScale : ContDiff ℝ ∞ solidScale :=
  ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.fst.pow 2)).sqrt
    fun p => (by positivity : (0 : ℝ) < 1 + p.1 ^ 2 + p.2.1 ^ 2).ne'

theorem contDiff_solidDir : ContDiff ℝ ∞ solidDir := by
  have ha : ContDiff ℝ ∞ solidAngle :=
    contDiff_const.mul (contDiff_bandHeight.comp contDiff_snd.snd)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_fst, contDiff_snd.fst, ha.cos, ha.sin]

theorem contMDiff_solidPoint : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ solidPoint := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (((contDiff_solidScale.inv fun p => (solidScale_pos p).ne').smul
    contDiff_solidDir).contMDiff).codRestrict_sphere _

/-- The fibres of the map are the translates by whole turns. -/
theorem solidPoint_eq_iff {p q : ℝ × ℝ × ℝ} :
    solidPoint p = solidPoint q ↔
      p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ ∃ n : ℤ, bandHeight q.2.2 = bandHeight p.2.2 + n := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  constructor
  · intro h
    have he : ∀ i, (solidScale p)⁻¹ * solidDir p i = (solidScale q)⁻¹ * solidDir q i := fun i =>
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) (congrArg Subtype.val h)
    obtain ⟨h0, h1, h2, h3⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨he 0, he 1, he 2, he 3⟩
    simp only [solidDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    have hsq : (solidScale p)⁻¹ ^ 2 = (solidScale q)⁻¹ ^ 2 := by
      linear_combination (congrArg (· ^ 2) h2) + (congrArg (· ^ 2) h3) -
        (solidScale p)⁻¹ ^ 2 * Real.cos_sq_add_sin_sq (solidAngle p) +
        (solidScale q)⁻¹ ^ 2 * Real.cos_sq_add_sin_sq (solidAngle q)
    rw [pow_left_inj₀ (inv_nonneg.2 (solidScale_pos p).le) (inv_nonneg.2 (solidScale_pos q).le)
      two_ne_zero] at hsq
    have hne : (solidScale q)⁻¹ ≠ 0 := inv_ne_zero (solidScale_pos q).ne'
    rw [hsq] at h0 h1 h2 h3
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hne h2).symm (mul_left_cancel₀ hne h3).symm)
    refine ⟨mul_left_cancel₀ hne h0, mul_left_cancel₀ hne h1, n, ?_⟩
    refine mul_left_cancel₀ hpi ?_
    simp only [solidAngle] at hn
    linear_combination hn
  · rintro ⟨h0, h1, n, hn⟩
    refine Subtype.ext ?_
    have ha : solidAngle q = solidAngle p + n * (2 * Real.pi) := by
      simp only [solidAngle, hn]
      ring
    rw [coe_solidPoint, coe_solidPoint, solidScale, solidScale, solidDir, solidDir, h0, h1, ha,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The map preserves orientation. -/
theorem preservesAt_solidPoint (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) solidPoint p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd := contMDiff_solidPoint.mdifferentiable (by simp) p
  have hg : MDifferentiableAt (𝓡 3) (𝓡 3) (solidPoint ∘ Knot.coords3) (Skein.ofCoords3 p) :=
    (contMDiff_solidPoint.mdifferentiable (by simp) _).comp _
      Knot.coords3.differentiableAt.mdifferentiableAt
  suffices h : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      (solidPoint ∘ Knot.coords3) (Skein.ofCoords3 p) by
    exact (h.comp (preserves_ofCoords3 p) hg
      Skein.ofCoords3.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [Skein.coords3_ofCoords3])
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hg]
  have hρ := ((contDiff_solidScale.inv fun q => (solidScale_pos q).ne').differentiable
    (by simp) p).hasFDerivAt
  have hN := (contDiff_solidDir.differentiable (by simp) p).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => ((solidPoint ∘ Knot.coords3) y : EuclideanSpace ℝ (Fin 4)))
      (((solidScale p)⁻¹ • fderiv ℝ solidDir p +
        (fderiv ℝ (fun q => (solidScale q)⁻¹) p).smulRight (solidDir p)).comp Knot.coords3)
      (Skein.ofCoords3 p) := by
    refine HasFDerivAt.comp (g := fun q => (solidPoint q : EuclideanSpace ℝ (Fin 4)))
      (Skein.ofCoords3 p) ?_ Knot.coords3.hasFDerivAt
    rw [Skein.coords3_ofCoords3]
    exact hρ.smul hN
  have hh : HasDerivAt bandHeight (deriv bandHeight p.2.2) p.2.2 :=
    (contDiff_bandHeight.differentiable (by simp) _).hasDerivAt
  have hz : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ))
  have ha : HasFDerivAt solidAngle ((2 * Real.pi) • deriv bandHeight p.2.2 •
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (hh.comp_hasFDerivAt p hz).const_mul _
  have hv : ∀ (i : Fin 4) (v : ℝ × ℝ × ℝ), fderiv ℝ solidDir p v i =
      (![v.1, v.2.1, -Real.sin (solidAngle p) * (2 * Real.pi * deriv bandHeight p.2.2 * v.2.2),
        Real.cos (solidAngle p) * (2 * Real.pi * deriv bandHeight p.2.2 * v.2.2)] :
          Fin 4 → ℝ) i := by
    intro i v
    have h : fderiv ℝ solidDir p v i = fderiv ℝ (fun q => solidDir q i) p v := by
      rw [show (fun q => solidDir q i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ solidDir from rfl,
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hN).fderiv]
      rfl
    rw [h]
    fin_cases i
    · simp [solidDir, hasFDerivAt_fst.fderiv]
    · have hy : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
        hasFDerivAt_fst.comp p (hasFDerivAt_snd (𝕜 := ℝ))
      simp [solidDir, hy.fderiv]
    · simp [solidDir, ha.cos.fderiv, mul_assoc]
    · simp [solidDir, ha.sin.fderiv, mul_assoc]
  rw [hcomp.fderiv, Module.Basis.det_apply]
  have hc := Real.cos_sq_add_sin_sq (solidAngle p)
  set c := Real.cos (solidAngle p) with hc'
  set s := Real.sin (solidAngle p) with hs'
  set δ := 2 * Real.pi * deriv bandHeight p.2.2 with hδ'
  set r := (solidScale p)⁻¹ with hr'
  have hpos : 0 < r ^ 4 * δ := by
    have := deriv_bandHeight_pos p.2.2
    have := inv_pos.2 (solidScale_pos p)
    positivity
  refine hpos.trans_eq ?_
  set w := fderiv ℝ (fun q => (solidScale q)⁻¹) p with hw
  rw [show ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.det = M.transpose.det from
    fun M => M.det_transpose.symm]
  rw [show Matrix.transpose ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix _) =
      !![r * p.1, r * p.2.1, r * c, r * s;
        r + w (1, 0, 0) * p.1, w (1, 0, 0) * p.2.1, w (1, 0, 0) * c, w (1, 0, 0) * s;
        w (0, 1, 0) * p.1, r + w (0, 1, 0) * p.2.1, w (0, 1, 0) * c, w (0, 1, 0) * s;
        w (0, 0, 1) * p.1, w (0, 0, 1) * p.2.1, -(r * (s * δ)) + w (0, 0, 1) * c,
          r * (c * δ) + w (0, 0, 1) * s] from Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [Module.Basis.toMatrix_apply, hv, coe_solidPoint, Skein.coords3_ofCoords3, solidDir,
        Knot.coords3_apply (EuclideanSpace.single _ _), Fin.cons, Fin.cases, Fin.induction,
        Fin.induction.go, ← hc', ← hs', ← hr']]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, Fin.castSucc]
  linear_combination -(r ^ 4 * δ) * hc

/-- The map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_solidPoint (p : ℝ × ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ solidPoint p := by
  obtain ⟨A, hA, -⟩ := preservesAt_solidPoint p
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun q => contMDiff_solidPoint q)
    ((funext hA : ⇑A = _) ▸ A.bijective)

/-- The exchange `(z₁, z₂) ↦ (conj z₂, z₁)` of the two solid tori. -/
def swapTori : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[x 2, -x 3, x 0, x 1]
  invFun x := !₂[x 2, x 3, x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    congr 1
    simp
    ring

@[simp]
theorem swapTori_apply (x : EuclideanSpace ℝ (Fin 4)) : swapTori x = !₂[x 2, -x 3, x 0, x 1] :=
  rfl

theorem det_swapTori : LinearMap.det (swapTori.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, LinearMap.toMatrix_apply, Fin.succAbove, Fin.castSucc]

end BordismPresentation.ModularFunctor

end
