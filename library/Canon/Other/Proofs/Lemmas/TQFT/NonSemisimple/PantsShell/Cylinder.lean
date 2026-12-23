import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Plane
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Inversion

/-!
# The cylinder of the left sphere in the shell

The cylinder of a sphere is a part of space between two round spheres about the origin, each level
parametrised as the left sphere of the shell is, its height of slope `1/16` at both ends as in the
collars of the cylinder.

## Main definitions

* `Canon.PantsShell.leftShell`: the sphere of a height, parametrised as the left sphere.
* `Canon.PantsShell.shellHeight`, `Canon.PantsShell.cylinderMap`.

## Main results

* `Canon.PantsShell.range_cylinderMap`, `Canon.PantsShell.isOrientationPreserving_cylinderMap`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.PantsShell

open RoundPants (leftCentre step)
open Canon.Manifold

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The left sphere in the shell -/

theorem sphereHeight_pos : 0 < sphereHeight :=
  Real.log_pos (by linarith [Real.sqrt_nonneg 3])

theorem leftCentre_eq : leftCentre = !₂[(-2 : ℝ), 0, 0] := rfl

theorem toShell_eq_of_norm {p : E3} (hp : p ≠ focus) :
    ‖toShell p‖ = 2 - √3 ↔ ‖p - leftCentre‖ = 1 := by
  have hk : (0 : ℝ) < 2 - √3 := by rw [← exp_neg_sphereHeight]; exact Real.exp_pos _
  have hN : ‖p - focus‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hp
  rw [← sq_eq_sq₀ (norm_nonneg _) hk.le, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  have h := norm_toShell_sq hp
  rw [norm_sq (p - focus), norm_sq (p + focus)] at h
  rw [norm_sq (p - focus)] at hN
  rw [norm_sq (p - leftCentre)]
  simp [leftCentre_eq, focus] at h hN ⊢
  constructor
  · intro e
    rw [e] at h
    refine mul_left_cancel₀ (show (6 - 4 * √3 : ℝ) ≠ 0 by
      nlinarith [sqrt_three_sq]) ?_
    linear_combination
      h + (-(p 0 - √3) ^ 2 - p 1 ^ 2 - p 2 ^ 2 - 8 * p 0 - 6 + 4 * √3) * sqrt_three_sq
  · intro e
    refine mul_right_cancel₀ hN ?_
    rw [h]
    linear_combination (-(6 - 4 * √3)) * e +
      (-(p 0 - √3) ^ 2 - p 1 ^ 2 - p 2 ^ 2 - 8 * p 0 - 6 + 4 * √3) * sqrt_three_sq

theorem left_add_ne_focus {v : E3} (hv : ‖v‖ = 1) : leftCentre + v ≠ focus := fun e ↦ by
  have h : v = focus - leftCentre := eq_sub_of_add_eq' e
  have h' := norm_sq v
  rw [hv, h] at h'
  simp [focus, leftCentre_eq] at h'
  nlinarith [Real.sqrt_nonneg 3, sqrt_three_sq]

theorem norm_toShell_left {v : E3} (hv : ‖v‖ = 1) :
    ‖toShell (leftCentre + v)‖ = 2 - √3 :=
  (toShell_eq_of_norm (left_add_ne_focus hv)).2 (by rwa [add_sub_cancel_left])

/-- The sphere of a height, parametrised as the left sphere of the shell. -/
def leftShell (w : ℝ) (v : E3) : E3 :=
  Real.exp (w + sphereHeight) • toShell (leftCentre + v)

theorem norm_leftShell (w : ℝ) {v : E3} (hv : ‖v‖ = 1) : ‖leftShell w v‖ = Real.exp w := by
  rw [leftShell, norm_smul, norm_toShell_left hv, ← exp_neg_sphereHeight, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_add, add_neg_cancel_right]

theorem leftShell_neg_sphereHeight (v : E3) :
    leftShell (-sphereHeight) v = toShell (leftCentre + v) := by
  simp [leftShell]

theorem turn_leftShell (w : ℝ) {v : E3} (hv : ‖v‖ = 1) :
    turn (leftShell w v) = leftShell (2 * sphereHeight - w) v := by
  rw [turn_apply, norm_leftShell w hv, leftShell, leftShell, smul_smul, ← exp_sphereHeight,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-! ### Its cone -/

/-- The left sphere of the shell, radially. -/
def leftCone (v : E3) : E3 := ‖v‖ • toShell (leftCentre + ‖v‖⁻¹ • v)

/-- The inverse of the cone. -/
def leftConeInv (y : E3) : E3 :=
  ((2 + √3) * ‖y‖) • (ofShell ((2 - √3) • ‖y‖⁻¹ • y) - leftCentre)

theorem norm_inv_norm_smul {v : E3} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 :=
  norm_smul_inv_norm hv

theorem norm_leftCone {v : E3} (hv : v ≠ 0) : ‖leftCone v‖ = (2 - √3) * ‖v‖ := by
  rw [leftCone, norm_smul, norm_norm, norm_toShell_left (norm_inv_norm_smul hv), mul_comm]

theorem leftConeInv_leftCone {v : E3} (hv : v ≠ 0) : leftConeInv (leftCone v) = v := by
  have hn := norm_ne_zero_iff.2 hv
  have hk : (2 : ℝ) - √3 ≠ 0 := by rw [← exp_neg_sphereHeight]; exact Real.exp_ne_zero _
  rw [leftConeInv, norm_leftCone hv, leftCone, smul_smul, smul_smul,
    show (2 - √3) * ((2 - √3) * ‖v‖)⁻¹ * ‖v‖ = 1 by field_simp, one_smul, ofShell_toShell,
    add_sub_cancel_left, smul_smul,
    show (2 + √3) * ((2 - √3) * ‖v‖) * ‖v‖⁻¹ = 1 by
      field_simp
      linear_combination -sqrt_three_sq, one_smul]

theorem leftCone_smul {a : ℝ} (ha : 0 < a) {v : E3} (hv : ‖v‖ = 1) :
    leftCone (a • v) = a • toShell (leftCentre + v) := by
  rw [leftCone, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ha,
    inv_smul_smul₀ ha.ne']

theorem contDiffAt_leftCone {v : E3} (hv : v ≠ 0) : ContDiffAt ℝ ∞ leftCone v :=
  (contDiffAt_norm ℝ hv).smul (ContDiffAt.comp (g := toShell) v
    (contDiffAt_toShell (left_add_ne_focus (norm_inv_norm_smul hv)))
    (contDiffAt_const.add
      (((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.2 hv)).smul contDiffAt_id)))

theorem bijective_fderiv_leftCone {v : E3} (hv : v ≠ 0) : Bijective (fderiv ℝ leftCone v) := by
  have hy : leftCone v ≠ 0 := fun e ↦ by
    have h := norm_leftCone hv
    rw [e, norm_zero, ← exp_neg_sphereHeight] at h
    have := norm_pos_iff.2 hv
    have := Real.exp_pos (-sphereHeight)
    nlinarith
  have hne : (2 - √3) • ‖leftCone v‖⁻¹ • leftCone v ≠ -middle := fun e ↦ by
    have h := congrArg norm e
    rw [norm_smul, norm_inv_norm_smul hy, ← exp_neg_sphereHeight, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h
    rw [mul_one, norm_neg, show ‖middle‖ = 1 by
      simp [middle, EuclideanSpace.norm_eq, Fin.sum_univ_three], Real.exp_eq_one_iff,
      neg_eq_zero] at h
    exact sphereHeight_pos.ne' h
  have hd : DifferentiableAt ℝ leftConeInv (leftCone v) := by
    have hn : DifferentiableAt ℝ (fun y : E3 ↦ ‖y‖) (leftCone v) :=
      (contDiffAt_norm ℝ hy).differentiableAt one_ne_zero
    have hu : DifferentiableAt ℝ (fun y : E3 ↦ (2 - √3) • ‖y‖⁻¹ • y) (leftCone v) :=
      ((hn.inv (norm_ne_zero_iff.2 hy)).smul differentiableAt_id).const_smul (2 - √3)
    have ho : DifferentiableAt ℝ (fun y : E3 ↦ ofShell ((2 - √3) • ‖y‖⁻¹ • y)) (leftCone v) :=
      DifferentiableAt.comp (g := ofShell) (leftCone v)
        ((contDiffAt_ofShell hne).differentiableAt (by simp)) hu
    exact (hn.const_mul (2 + √3)).smul (ho.sub_const leftCentre)
  have e := fderiv_comp v hd ((contDiffAt_leftCone hv).differentiableAt (by simp))
  rw [EventuallyEq.fderiv_eq (f₁ := leftConeInv ∘ leftCone) (f := id) (eventually_of_mem
    (isOpen_compl_singleton.mem_nhds hv) fun w hw ↦ leftConeInv_leftCone hw), fderiv_id] at e
  have hi : Injective (fderiv ℝ leftCone v) := fun a b hab ↦
    (DFunLike.congr_fun e a).trans
      ((congrArg (fderiv ℝ leftConeInv (leftCone v)) hab).trans (DFunLike.congr_fun e b).symm)
  exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ leftCone v).toLinearMap) hi⟩

private theorem hasFDerivAt_norm_axis :
    HasFDerivAt (fun v : E3 ↦ ‖v‖) (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)
      (EuclideanSpace.single 0 1) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)).norm_sq.sqrt
    (by simp)
  refine (h.congr_of_eventuallyEq (.of_forall fun v ↦ by simp)).congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_single_left]

/-- The cone keeps the orientation on the first axis. -/
theorem preservesOrientationAt_leftCone_axis :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) leftCone
      (EuclideanSpace.single 0 1) := by
  set e : E3 := EuclideanSpace.single 0 1
  set p : E3 := leftCentre + e with hp
  have he : ‖e‖ = 1 := by simp [e]
  set M := fderiv ℝ toShell p
  have hM : 0 < LinearMap.det M.toLinearMap := by
    have h := (preservesOrientation_self_iff_det_pos _ _).1
      (preservesOrientationAt_toShell (left_add_ne_focus he))
    rwa [Skein.Closure.differential_eq_fderiv] at h
  have hpe : p = slicePoint (-1) := by
    rw [hp, leftCentre_eq]
    ext i
    fin_cases i <;> simp [e]
    norm_num
  have hq : ∀ q : ℂ, q.re < 0 → q ≠ (√3 : ℝ) := fun q hq h ↦ by
    rw [h, Complex.ofReal_re] at hq
    exact hq.not_ge (Real.sqrt_nonneg 3)
  have hc : ∀ c : ℝ, slicePoint (c : ℂ) = c • e := fun c ↦ by
    ext i
    fin_cases i <;> simp [e]
  have hM0 : M e = (2 * √3 / (√3 + 1) ^ 2) • e := by
    have h1 : HasDerivAt (fun s : ℝ ↦ slicePoint (((-1 + s : ℝ) : ℂ))) e 0 := by
      have h := slicePoint.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id' (0 : ℝ)).const_add (-1 : ℝ)).ofReal_comp)
      refine h.congr_deriv ?_
      ext i
      fin_cases i <;> simp [e]
    have h2 := ((contDiffAt_toShell (left_add_ne_focus he)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp [← hp, hpe])
    have h3 : HasDerivAt (fun s : ℝ ↦ toShellSlice ((-1 + s : ℝ) : ℂ))
        ((2 * √3 / (√3 + 1) ^ 2 : ℝ) : ℂ) 0 := by
      have hr : HasDerivAt (fun s : ℝ ↦ ((√3 + (-1 + s)) / (√3 - (-1 + s)) : ℝ))
          (2 * √3 / (√3 + 1) ^ 2) 0 := by
        have hne : √3 - (-1 + (0 : ℝ)) ≠ 0 := by
          have := Real.sqrt_nonneg 3
          linarith
        refine ((((hasDerivAt_id' (0 : ℝ)).const_add (-1)).const_add √3).div
          (((hasDerivAt_id' (0 : ℝ)).const_add (-1)).const_sub √3) hne).congr_deriv ?_
        field_simp
        ring
      exact hr.ofReal_comp.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [toShellSlice])
    refine h2.unique ((slicePoint.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).congr_of_eventuallyEq
      ?_ |>.congr_deriv ?_)
    · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
      exact toShell_slicePoint (hq _ (by simp; linarith [mem_Iio.1 hs]))
    · exact hc _
  have hval : toShell p = ((√3 - 1) / (√3 + 1)) • e := by
    rw [hpe, toShell_slicePoint (hq _ (by simp))]
    have hr : toShellSlice (-1) = (((√3 - 1) / (√3 + 1) : ℝ) : ℂ) := by
      simp [toShellSlice, sub_eq_add_neg]
    rw [hr, hc]
  -- the derivative is that of the coordinates after a stretching of the axis
  set k : ℝ := (√3 - 1) / (√3 + 1) / (2 * √3 / (√3 + 1) ^ 2) with hk
  set A : E3 →L[ℝ] E3 :=
    ContinuousLinearMap.id ℝ E3 + (k - 1) • (EuclideanSpace.proj 0).smulRight e
  have hd : HasFDerivAt leftCone (M.comp A) e := by
    have hn := hasFDerivAt_norm_axis
    have hu : HasFDerivAt (fun v : E3 ↦ ‖v‖⁻¹ • v)
        (ContinuousLinearMap.id ℝ E3 - (EuclideanSpace.proj 0).smulRight e) e := by
      refine (((hasDerivAt_inv (show ‖e‖ ≠ 0 by simp [he])).comp_hasFDerivAt e hn).smul
        (hasFDerivAt_id e)).congr_fderiv ?_
      ext v i
      simp [he, e]
      ring
    have hT : HasFDerivAt toShell M (leftCentre + ‖e‖⁻¹ • e) := by
      rw [he, inv_one, one_smul]
      exact ((contDiffAt_toShell (left_add_ne_focus he)).differentiableAt (by simp)).hasFDerivAt
    have hg := hT.comp e (hu.const_add leftCentre)
    have key : ∀ v, M (A v) = M v +
        (v 0 * ((√3 - 1) / (√3 + 1)) - v 0 * (2 * √3 / (√3 + 1) ^ 2)) • e := fun v ↦ by
      have hpos : (2 * √3 / (√3 + 1) ^ 2 : ℝ) ≠ 0 := by positivity
      simp only [A, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, map_add, map_smul, hM0, smul_smul]
      congr 2
      rw [hk, sub_mul, div_mul_eq_mul_div, mul_comm (v 0), one_mul]
      field_simp
    refine (hn.smul hg).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, key]
    simp [map_smul, hM0, smul_smul]
    rw [show toShell (leftCentre + EuclideanSpace.single 0 1) = _ from hval]
    module
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [Skein.Closure.differential_eq_fderiv, hd.fderiv]
  show 0 < LinearMap.det (M.toLinearMap.comp A.toLinearMap)
  rw [LinearMap.det_comp]
  refine mul_pos hM ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, A, e]
  have h1 : (1 : ℝ) < √3 := by rw [Real.lt_sqrt] <;> norm_num
  rw [hk]
  exact div_pos (div_pos (by linarith) (by linarith)) (by positivity)

/-- The cone keeps the orientation. -/
theorem preservesOrientationAt_leftCone {v : E3} (hv : v ≠ 0) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) leftCone v :=
  PreservesOrientationAt.of_isPreconnected
    (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : E3)).isConnected.isPreconnected
    (fun w hw ↦ ((contDiffAt_leftCone hw).of_le (by simp)).contMDiffAt)
    (fun w hw ↦ by rw [Skein.Closure.differential_eq_fderiv]; exact bijective_fderiv_leftCone hw)
    (by simp) preservesOrientationAt_leftCone_axis hv

/-! ### The height -/

/-- A height on the unit interval from `a` to `b`, of slope `1/16` near the ends. -/
def shellHeight (a b t : ℝ) : ℝ := a + t / 16 + step t * (b - a - 1 / 16)

theorem contDiff_shellHeight (a b : ℝ) : ContDiff ℝ ∞ (shellHeight a b) :=
  (contDiff_const.add (contDiff_id.div_const _)).add
    (RoundPants.contDiff_step.mul contDiff_const)

theorem shellHeight_of_le (a b : ℝ) {t : ℝ} (h : t ≤ 3 / 10) :
    shellHeight a b t = a + t / 16 := by
  simp [shellHeight, RoundPants.step_of_le h]

theorem shellHeight_of_ge (a b : ℝ) {t : ℝ} (h : 7 / 10 ≤ t) :
    shellHeight a b t = b - (1 - t) / 16 := by
  simp [shellHeight, RoundPants.step_of_ge h]
  ring

theorem shellHeight_zero (a b : ℝ) : shellHeight a b 0 = a := by
  rw [shellHeight_of_le _ _ (by norm_num), zero_div, add_zero]

theorem shellHeight_one (a b : ℝ) : shellHeight a b 1 = b := by
  rw [shellHeight_of_ge _ _ (by norm_num)]
  ring

variable {a b : ℝ} (hab : a + 1 / 16 ≤ b)
include hab

theorem strictMono_shellHeight : StrictMono (shellHeight a b) := fun s t h ↦ by
  have := mul_le_mul_of_nonneg_right (RoundPants.monotone_step h.le)
    (show (0 : ℝ) ≤ b - a - 1 / 16 by linarith)
  simp only [shellHeight]
  linarith

theorem deriv_shellHeight_pos (t : ℝ) : 0 < deriv (shellHeight a b) t := by
  have h := ((((hasDerivAt_id' t).div_const 16).const_add a).add
    (((RoundPants.contDiff_step.differentiable (by simp)) t).hasDerivAt.mul_const
      (b - a - 1 / 16)))
  rw [show deriv (shellHeight a b) t = _ from h.deriv]
  have := mul_nonneg (RoundPants.monotone_step.deriv_nonneg (x := t))
    (show (0 : ℝ) ≤ b - a - 1 / 16 by linarith)
  linarith

omit hab

/-! ### The cylinder -/

/-- The cylinder over the sphere between two heights of the shell. -/
def cylinderMap (a b : ℝ) (p : UnitSphere 2 × Icc (0 : ℝ) 1) : E3 :=
  leftShell (shellHeight a b p.2) p.1

/-- The cylinder in polar coordinates, before the cone. -/
private def polarMap (a b : ℝ) (p : UnitSphere 2 × ℝ) : E3 :=
  Real.exp (shellHeight a b p.2 + sphereHeight) • (p.1 : E3)

private theorem cylinderMap_eq (a b : ℝ) :
    cylinderMap a b = leftCone ∘ polarMap a b ∘ Prod.map id Subtype.val :=
  funext fun p ↦ (leftCone_smul (Real.exp_pos _) (norm_eq_of_mem_sphere p.1)).symm

private theorem contMDiff_polarMap (a b : ℝ) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (polarMap a b) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ((Real.contDiff_exp.comp ((contDiff_shellHeight a b).add contDiff_const)).contMDiff.comp
    contMDiff_snd).smul (contMDiff_coe_sphere.comp contMDiff_fst)

private theorem polarMap_ne_zero (a b : ℝ) (p : UnitSphere 2 × ℝ) : polarMap a b p ≠ 0 :=
  smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere p.1)

private theorem contMDiff_val :
    ContMDiff (collarModel 2) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map id Subtype.val : UnitSphere 2 × Icc (0 : ℝ) 1 → UnitSphere 2 × ℝ) :=
  contMDiff_id.prodMap contMDiff_subtypeVal_Icc

theorem contMDiff_cylinderMap (a b : ℝ) :
    ContMDiff (collarModel 2) (𝓡 3) ∞ (cylinderMap a b) := by
  rw [cylinderMap_eq]
  exact fun p ↦ (contDiffAt_leftCone (polarMap_ne_zero a b _)).contMDiffAt.comp p
    (((contMDiff_polarMap a b).comp contMDiff_val) p)

theorem norm_cylinderMap (a b : ℝ) (p : UnitSphere 2 × Icc (0 : ℝ) 1) :
    ‖cylinderMap a b p‖ = Real.exp (shellHeight a b p.2) :=
  norm_leftShell _ (norm_eq_of_mem_sphere p.1)

theorem cylinderMap_collarBot (a b : ℝ) (x : UnitSphere 2) :
    ∀ᶠ q in 𝓝 (x, (0 : EuclideanHalfSpace 1)),
      cylinderMap a b (cylinderCollarBot _ q) =
        RadialCollar.radius (1 / 4) 1 (halfLineCoord q.2) • leftShell a q.1 := by
  have hc : Continuous fun q : UnitSphere 2 × EuclideanHalfSpace 1 ↦
      collarProfile (halfLineCoord q.2) :=
    contDiff_collarProfile.continuous.comp
      ((contMDiff_halfLineCoord (n := 0)).continuous.comp continuous_snd)
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds
    (show collarProfile (halfLineCoord (0 : EuclideanHalfSpace 1)) < 3 / 10 by
      rw [halfLineCoord_zero, collarProfile_zero]; norm_num))] with q hq
  show leftShell (shellHeight a b (collarProfile (halfLineCoord q.2))) q.1 = _
  rw [shellHeight_of_le a b (le_of_lt hq), leftShell, leftShell, smul_smul, RadialCollar.radius,
    one_mul, ← Real.exp_add]
  congr 2
  ring

theorem cylinderMap_collarTop (a b : ℝ) (x : UnitSphere 2) :
    ∀ᶠ q in 𝓝 (x, (0 : EuclideanHalfSpace 1)),
      cylinderMap a b (cylinderCollarTop _ q) =
        RadialCollar.radius (-1 / 4) 1 (halfLineCoord q.2) • leftShell b q.1 := by
  have hc : Continuous fun q : UnitSphere 2 × EuclideanHalfSpace 1 ↦
      collarProfile (halfLineCoord q.2) :=
    contDiff_collarProfile.continuous.comp
      ((contMDiff_halfLineCoord (n := 0)).continuous.comp continuous_snd)
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds
    (show collarProfile (halfLineCoord (0 : EuclideanHalfSpace 1)) < 3 / 10 by
      rw [halfLineCoord_zero, collarProfile_zero]; norm_num))] with q hq
  show leftShell (shellHeight a b (1 - collarProfile (halfLineCoord q.2))) q.1 = _
  rw [shellHeight_of_ge a b
      (by linarith [show collarProfile (halfLineCoord q.2) < 3 / 10 from hq]),
    leftShell, leftShell, smul_smul,
    RadialCollar.radius, one_mul, ← Real.exp_add]
  congr 2
  ring

theorem injective_cylinderMap (hab : a + 1 / 16 ≤ b) : Injective (cylinderMap a b) := fun p q h ↦ by
  have hn := congrArg norm h
  rw [norm_cylinderMap, norm_cylinderMap, Real.exp_eq_exp] at hn
  have ht : p.2 = q.2 := Subtype.ext ((strictMono_shellHeight hab).injective hn)
  refine Prod.ext (Subtype.ext ?_) ht
  rw [cylinderMap, cylinderMap, leftShell, leftShell, hn] at h
  exact add_left_cancel (injective_toShell (smul_right_injective _ (Real.exp_ne_zero _) h))

theorem range_cylinderMap (hab : a + 1 / 16 ≤ b) :
    range (cylinderMap a b) = {y | ‖y‖ ∈ Icc (Real.exp a) (Real.exp b)} := by
  have hmono := (strictMono_shellHeight hab).monotone
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨p, rfl⟩
    rw [mem_ofPred_eq, norm_cylinderMap, mem_Icc, Real.exp_le_exp, Real.exp_le_exp]
    exact ⟨by simpa [shellHeight_zero] using hmono p.2.2.1,
      by simpa [shellHeight_one] using hmono p.2.2.2⟩
  · have hy0 : 0 < ‖y‖ := (Real.exp_pos a).trans_le hy.1
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc zero_le_one
      (contDiff_shellHeight a b).continuous.continuousOn
      (show Real.log ‖y‖ ∈ Icc (shellHeight a b 0) (shellHeight a b 1) by
        rw [shellHeight_zero, shellHeight_one, mem_Icc, Real.le_log_iff_exp_le hy0,
          Real.log_le_iff_le_exp hy0]
        exact hy)
    set y₀ : E3 := (2 - √3) • ‖y‖⁻¹ • y
    have hy₀ : ‖y₀‖ = 2 - √3 := by
      rw [norm_smul, norm_inv_norm_smul (norm_pos_iff.1 hy0), mul_one, ← exp_neg_sphereHeight,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hne : ofShell y₀ ≠ focus := fun e ↦ by
      have h := toShell_ofShell y₀
      rw [e] at h
      have hm : ‖toShell focus‖ = 1 := by
        simp [toShell, middle, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      rw [h, hy₀, ← exp_neg_sphereHeight, Real.exp_eq_one_iff, neg_eq_zero] at hm
      exact sphereHeight_pos.ne' hm
    have hv : ‖ofShell y₀ - leftCentre‖ = 1 :=
      (toShell_eq_of_norm hne).1 (by rw [toShell_ofShell]; exact hy₀)
    refine ⟨(⟨ofShell y₀ - leftCentre, mem_sphere_zero_iff_norm.2 hv⟩, ⟨t, ht⟩), ?_⟩
    show leftShell (shellHeight a b t) (ofShell y₀ - leftCentre) = y
    rw [leftShell, add_sub_cancel, toShell_ofShell, hte, Real.exp_add, Real.exp_log hy0,
      exp_sphereHeight, smul_smul, smul_smul,
      show ‖y‖ * (2 + √3) * (2 - √3) * ‖y‖⁻¹ = 1 by
        field_simp
        linear_combination -sqrt_three_sq, one_smul]

theorem injective_differential_cylinderMap (hab : a + 1 / 16 ≤ b)
    (p : UnitSphere 2 × Icc (0 : ℝ) 1) :
    Injective (differential (collarModel 2) (𝓡 3) (cylinderMap a b) p) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set q : UnitSphere 2 × ℝ := (p.1, p.2)
  have hf : ContDiff ℝ ∞ fun s ↦ Real.exp (shellHeight a b s + sphereHeight) :=
    Real.contDiff_exp.comp ((contDiff_shellHeight a b).add contDiff_const)
  have hP : Injective (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (polarMap a b) q) := by
    have h₁ := ((hf.differentiable (by simp) q.2).hasDerivAt.hasFDerivAt.hasMFDerivAt).comp q
      (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) q)
    have h₂ := (((contMDiff_coe_sphere (m := 1) (E := E3) (n := 2))
      q.1).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp q
      (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ)) q)
    have h₃ : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × E3)
        (fun z : UnitSphere 2 × ℝ ↦
          (Real.exp (shellHeight a b z.2 + sphereHeight), (z.1 : E3))) q _ :=
      ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
    have hF : ∀ z : ℝ × E3, HasFDerivAt (fun z : ℝ × E3 ↦ z.1 • z.2)
        (z.1 • ContinuousLinearMap.snd ℝ ℝ E3 +
          (ContinuousLinearMap.fst ℝ ℝ E3).smulRight z.2) z := fun z ↦
      hasFDerivAt_fst.fun_smul hasFDerivAt_snd
    have h := (hF _).hasMFDerivAt.comp q h₃
    intro ⟨v, τ⟩ ⟨v', τ'⟩ e
    rw [differential, show mfderiv _ _ (polarMap a b) q = _ from h.mfderiv] at e
    set ρ := Real.exp (shellHeight a b q.2 + sphereHeight)
    set ρ' := deriv (fun s ↦ Real.exp (shellHeight a b s + sphereHeight)) q.2
    have e' : ρ • sphereIncl q.1 v + (τ • ρ') • (q.1 : E3) =
        ρ • sphereIncl q.1 v' + (τ' • ρ') • (q.1 : E3) := e
    have hpos : 0 < ρ' := by
      rw [show ρ' = _ from ((((contDiff_shellHeight a b).differentiable (by simp)
        q.2).hasDerivAt.add_const sphereHeight).exp).deriv]
      exact mul_pos (Real.exp_pos _) (deriv_shellHeight_pos hab _)
    have horth : ∀ u, ⟪(q.1 : E3), sphereIncl q.1 u⟫ = 0 := fun u ↦ by
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
      rw [← range_mvfderiv_subtypeVal (n := 2) q.1]
      exact ⟨u, rfl⟩
    have hi := congrArg (fun z ↦ ⟪(q.1 : E3), z⟫) e'
    simp only [inner_add_right, inner_smul_right, horth, mul_zero, zero_add,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one, smul_eq_mul] at hi
    obtain rfl : τ = τ' := mul_right_cancel₀ hpos.ne' hi
    exact Prod.ext (injective_mvfderiv_subtypeVal_sphere (n := 2) q.1
      (smul_right_injective E3 (Real.exp_ne_zero _)
        (add_right_cancel (G := E3) e'))) rfl
  have hv : Injective (differential (collarModel 2) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map id Subtype.val : UnitSphere 2 × Icc (0 : ℝ) 1 → UnitSphere 2 × ℝ) p) := by
    rw [differential, mfderiv_prodMap mdifferentiableAt_id
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero), mfderiv_id]
    refine injective_id.prodMap ?_
    refine (injective_iff_map_eq_zero
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2)).2 fun u hu ↦ ?_
    have h1 : (1 : TangentSpace (𝓡∂ 1) p.2) ≠ 0 := fun h ↦ by
      have h' := mfderiv_subtypeVal_Icc_one p.2
      rw [h, map_zero] at h'
      exact zero_ne_one (α := ℝ) h'
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ)
      (show Module.finrank ℝ (TangentSpace (𝓡∂ 1) p.2) = 1 from finrank_euclideanSpace_fin) h1 u
    rw [map_smul, mfderiv_subtypeVal_Icc_one] at hu
    rw [show c = 0 from (mul_one c).symm.trans hu, zero_smul]
  rw [cylinderMap_eq, differential_comp (g := leftCone)
      (f := polarMap a b ∘ Prod.map id Subtype.val)
      ((contDiffAt_leftCone (polarMap_ne_zero a b _)).contMDiffAt.mdifferentiableAt (by simp))
      (((contMDiff_polarMap a b).comp contMDiff_val).mdifferentiableAt (by simp)),
    differential_comp (g := polarMap a b) ((contMDiff_polarMap a b).mdifferentiableAt (by simp))
      (contMDiff_val.mdifferentiableAt (by simp)), Skein.Closure.differential_eq_fderiv]
  exact (bijective_fderiv_leftCone (polarMap_ne_zero a b _)).1.comp (hP.comp hv)

theorem isOrientationPreserving_cylinderMap (hab : a + 1 / 16 ≤ b) :
    IsOrientationPreserving SphereCurves.sphere₂.cylinderOrientation (standardOrientation 3)
      (cylinderMap a b) := by
  intro p
  have : ConnectedSpace (UnitSphere 2) := SpherePlane.connectedSpace
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  have hfin : ∀ q, Bijective (differential (collarModel 2) (𝓡 3) (cylinderMap a b) q) := fun q ↦
    ⟨injective_differential_cylinderMap hab q,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (differential (collarModel 2) (𝓡 3) (cylinderMap a b) q).toLinearMap) (by simp)).1
        (injective_differential_cylinderMap hab q)⟩
  set x : UnitSphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine PreservesOrientationAt.of_isPreconnected (x := cylinderCollarBot _ (x, 0))
    isPreconnected_univ (fun q _ ↦ (contMDiff_cylinderMap a b q).of_le (by simp))
    (fun q _ ↦ hfin q) (mem_univ _) ?_ (mem_univ p)
  have ha : 0 < Real.exp (a + sphereHeight) := Real.exp_pos _
  have hσ : (0 : ℝ) < 1 / 4 := by norm_num
  refine PreservesOrientationAt.of_comp_right
    ((Bordism.cylinder (Diffeomorph.refl (𝓡 2) SphereCurves.sphere₂.carrier ∞)
      (isOrientationPreserving_id
        SphereCurves.sphere₂.orientation)).isOrientationPreserving_inCollar
        (x, (0 : EuclideanHalfSpace 1)))
    (PreservesOrientationAt.congr
      (f := leftCone ∘ RadialCollar.halfCollar 0 (1 / 4) (Real.exp (a + sphereHeight))) ?_ ?_)
    ((contMDiff_cylinderMap a b).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_cylinderCollarBot _).mdifferentiableAt (by simp))
  · have h0 : RadialCollar.halfCollar 0 (1 / 4) (Real.exp (a + sphereHeight))
        (x, (0 : EuclideanHalfSpace 1)) = Real.exp (a + sphereHeight) • (x : E3) := by
      simp [RadialCollar.halfCollar, RadialCollar.collarMap, RadialCollar.radius_zero,
        halfLineCoord_zero]
    refine PreservesOrientationAt.comp (o' := standardOrientation 3) ?_ ?_ ?_ ?_
    · rw [h0]
      exact preservesOrientationAt_leftCone
        (smul_ne_zero ha.ne' (ne_zero_of_mem_unit_sphere x))
    · have h := RadialCollar.preservesOrientationAt_halfCollar (c := (0 : E3)) ha hσ.ne'
        (x, (0 : EuclideanHalfSpace 1))
      rwa [if_pos hσ] at h
    · rw [h0]
      exact (contDiffAt_leftCone (smul_ne_zero ha.ne'
        (ne_zero_of_mem_unit_sphere x))).contMDiffAt.mdifferentiableAt (by simp)
    · exact MDifferentiableAt.comp (g := RadialCollar.collarMap 0 (1 / 4) _) _
        ((RadialCollar.isLocalDiffeomorph_collarMap ha hσ.ne' _).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMap
          ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero))
  · filter_upwards [cylinderMap_collarBot a b x] with q hq
    rw [comp_apply, hq, comp_apply, RadialCollar.halfCollar, RadialCollar.collarMap, zero_add,
      leftCone_smul (RadialCollar.radius_pos ha _) (norm_eq_of_mem_sphere _), leftShell, smul_smul]
    congr 1
    simp [RadialCollar.radius]
    ring

end Canon.PantsShell

end
