import Canon.Other.Proofs.Lemmas.Manifold.Slab.GermPlacement
import Canon.Other.Proofs.Lemmas.Manifold.SliceMotion
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Round pants as a shell

An inversion followed by a mirror makes the two unit spheres about `(∓2, 0, 0)` concentric: it
sends `(-√3, 0, 0)` to the origin and `(√3, 0, 0)` to infinity, the left sphere to the sphere of
radius `2 - √3` and the right one to that of radius `2 + √3`, and the plane `y = 0` to itself by
`q ↦ (√3 + q) / (√3 - q)`. In the shell the lanes are the stereographic coordinates of the
direction and the height is the logarithm of the radius: this is a positive chart.

## Main definitions

* `Canon.PantsShell.toShell`, `Canon.PantsShell.ofShell`: the two changes of coordinates.
* `Canon.PantsShell.toShellSlice`, `Canon.PantsShell.ofShellSlice`: the same in the plane `y = 0`.
* `Canon.PantsShell.chart`: lane, height and depth.

## Main results

* `Canon.PantsShell.ofShell_toShell`, `Canon.PantsShell.norm_toShell_sq`
* `Canon.PantsShell.preservesOrientationAt_toShell`, `Canon.PantsShell.isPositiveEmbedding_chart`
-/

noncomputable section

open Set Function Complex
open scoped ContDiff

namespace Canon.PantsShell

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point on the first axis that goes to infinity. -/
def focus : E3 := !₂[√3, 0, 0]

/-- The point on the first axis that becomes the image of the origin. -/
def middle : E3 := !₂[1, 0, 0]

/-- The first coordinate turned round. -/
def flip : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 -
    (2 : ℝ) • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

theorem flip_apply (p : E3) : flip p = !₂[-(p 0), p 1, p 2] := by
  ext i
  fin_cases i <;> simp [flip]
  ring

theorem norm_flip (p : E3) : ‖flip p‖ = ‖p‖ := by
  simp [flip_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Space read in the shell. -/
def toShell (p : E3) : E3 := -middle + (2 * √3 / ‖p - focus‖ ^ 2) • flip (p - focus)

/-- The shell read back in space. -/
def ofShell (y : E3) : E3 := focus + (2 * √3 / ‖y + middle‖ ^ 2) • flip (y + middle)

theorem norm_sq (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem flip_flip (p : E3) : flip (flip p) = p := by
  ext i
  fin_cases i <;> simp [flip_apply]

theorem sqrt_three_sq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- Inversion and mirror twice give the point back. -/
private theorem inversion_inversion (v : E3) :
    (2 * √3 / ‖(2 * √3 / ‖v‖ ^ 2) • flip v‖ ^ 2) • flip ((2 * √3 / ‖v‖ ^ 2) • flip v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hc : (0 : ℝ) < 2 * √3 := by positivity
  rw [norm_smul, norm_flip, mul_pow, Real.norm_eq_abs, sq_abs, map_smul, flip_flip, smul_smul]
  convert one_smul ℝ v
  field_simp

theorem ofShell_toShell (p : E3) : ofShell (toShell p) = p := by
  rw [ofShell, show toShell p + middle = (2 * √3 / ‖p - focus‖ ^ 2) • flip (p - focus) by
    rw [toShell]; abel, inversion_inversion, add_sub_cancel]

theorem toShell_ofShell (y : E3) : toShell (ofShell y) = y := by
  rw [toShell, show ofShell y - focus = (2 * √3 / ‖y + middle‖ ^ 2) • flip (y + middle) by
    rw [ofShell]; abel, inversion_inversion]
  abel

theorem injective_toShell : Injective toShell := LeftInverse.injective ofShell_toShell

theorem contDiffAt_toShell {p : E3} (h : p ≠ focus) : ContDiffAt ℝ ∞ toShell p := by
  have hn : ‖p - focus‖ ^ 2 ≠ 0 := by
    simpa [sub_eq_zero] using h
  have hs : ContDiffAt ℝ ∞ (fun q : E3 ↦ ‖q - focus‖ ^ 2) p :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  exact contDiffAt_const.add ((contDiffAt_const.div hs hn).smul
    (flip.contDiff.contDiffAt.comp p (contDiffAt_id.sub contDiffAt_const)))

theorem contDiffAt_ofShell {y : E3} (h : y ≠ -middle) : ContDiffAt ℝ ∞ ofShell y := by
  have hn : ‖y + middle‖ ^ 2 ≠ 0 := by
    simpa [add_eq_zero_iff_eq_neg] using h
  have hs : ContDiffAt ℝ ∞ (fun q : E3 ↦ ‖q + middle‖ ^ 2) y :=
    (contDiffAt_id.add contDiffAt_const).norm_sq ℝ
  exact contDiffAt_const.add ((contDiffAt_const.div hs hn).smul
    (flip.contDiff.contDiffAt.comp y (contDiffAt_id.add contDiffAt_const)))

/-- The radius in the shell is the ratio of the distances from the two foci. -/
theorem norm_toShell_sq {p : E3} (h : p ≠ focus) :
    ‖toShell p‖ ^ 2 * ‖p - focus‖ ^ 2 = ‖p + focus‖ ^ 2 := by
  have hn : ‖p - focus‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using h
  set N := ‖p - focus‖ ^ 2 with hN
  have hd : N = (p 0 - √3) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by rw [hN, norm_sq]; simp [focus]
  have hs : toShell p = !₂[-1 + 2 * √3 / N * (√3 - p 0), 2 * √3 / N * p 1, 2 * √3 / N * p 2] := by
    ext i
    fin_cases i <;> simp [toShell, middle, flip_apply, ← hN] <;> simp [focus]
  rw [hs, norm_sq, norm_sq (p + focus)]
  simp only [focus, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp
  linear_combination (N - 4 * √3 ^ 2) * hd

theorem ne_focus_of_one_le {p : E3} (h : 1 ≤ ‖p - !₂[2, 0, 0]‖) : p ≠ focus := by
  rintro rfl
  have h1 : ‖focus - !₂[(2 : ℝ), 0, 0]‖ ^ 2 = 7 - 4 * √3 := by
    rw [norm_sq]; simp [focus]; linear_combination sqrt_three_sq
  have h3 : (3 : ℝ) / 2 < √3 := by rw [Real.lt_sqrt] <;> norm_num
  nlinarith

theorem ne_neg_middle_toShell {p : E3} (h : p ≠ focus) : toShell p ≠ -middle := fun e ↦ h <| by
  rw [← ofShell_toShell p, e]
  simp [ofShell]

theorem bijective_fderiv_toShell {p : E3} (h : p ≠ focus) : Bijective (fderiv ℝ toShell p) := by
  have e := fderiv_comp p ((contDiffAt_ofShell (ne_neg_middle_toShell h)).differentiableAt
    (by simp)) ((contDiffAt_toShell h).differentiableAt (by simp))
  rw [show ofShell ∘ toShell = id from funext ofShell_toShell, fderiv_id] at e
  have hi : Injective (fderiv ℝ toShell p) := fun v w hvw ↦
    (DFunLike.congr_fun e v).trans
      ((congrArg (fderiv ℝ ofShell (toShell p)) hvw).trans (DFunLike.congr_fun e w).symm)
  exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ toShell p).toLinearMap) hi⟩

/-- The coordinates of the shell keep the orientation. -/
theorem preservesOrientationAt_toShell {p : E3} (h : p ≠ focus) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) toShell p := by
  have hc : IsPreconnected ({focus}ᶜ : Set E3) :=
    (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) focus).isConnected.isPreconnected
  have h0 : (0 : E3) ≠ focus := fun e ↦ by
    have := congrArg (fun v : E3 ↦ v 0) e
    have h3 : (0 : ℝ) < √3 := by positivity
    simp [focus] at this
    linarith
  refine PreservesOrientationAt.of_isPreconnected (x := 0) hc
    (fun q hq ↦ ((contDiffAt_toShell hq).of_le (by simp)).contMDiffAt)
    (fun q hq ↦ by rw [Skein.Closure.differential_eq_fderiv]; exact bijective_fderiv_toShell hq)
    h0 ?_ h
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  -- at the origin the derivative is a positive multiple of the identity
  have hd : HasFDerivAt toShell ((2 * √3 / 3) • ContinuousLinearMap.id ℝ E3) 0 := by
    have hv : HasFDerivAt (fun q : E3 ↦ q - focus) (ContinuousLinearMap.id ℝ E3) 0 :=
      (hasFDerivAt_id _).sub_const _
    have hN := hv.norm_sq
    have hne : ‖(0 : E3) - focus‖ ^ 2 = 3 := by
      rw [norm_sq]; simp [focus]
    have hF := (((hasDerivAt_inv (by rw [hne]; norm_num : ‖(0 : E3) - focus‖ ^ 2 ≠
      0)).comp_hasFDerivAt
      (0 : E3) hN).const_mul (2 * √3)).smul (flip.hasFDerivAt.comp (0 : E3) hv)
    have hf : ‖(!₂[√3, 0, 0] : E3)‖ = √3 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine (hF.const_add (-middle)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    ext i
    fin_cases i <;>
      simp [hf, flip_apply, focus, PiLp.inner_apply, Fin.sum_univ_three] <;>
      field_simp <;> simp
    ring
  rw [Skein.Closure.differential_eq_fderiv, hd.fderiv]
  have : (0 : ℝ) < 2 * √3 / 3 := by positivity
  simp [LinearMap.det_smul]

/-! ### The plane -/

/-- The plane of the slice read in the shell. -/
def toShellSlice (q : ℂ) : ℂ := (√3 + q) / (√3 - q)

/-- The plane of the shell read back. -/
def ofShellSlice (η : ℂ) : ℂ := √3 * (η - 1) / (η + 1)

theorem toShell_slicePoint {q : ℂ} (h : q ≠ (√3 : ℝ)) :
    toShell (slicePoint q) = slicePoint (toShellSlice q) := by
  have hN : ‖slicePoint q - focus‖ ^ 2 = normSq ((√3 : ℂ) - q) := by
    rw [norm_sq, normSq_apply]; simp [focus]; ring
  have hne : normSq ((√3 : ℂ) - q) ≠ 0 := by
    exact normSq_eq_zero.not.2 (sub_ne_zero.2 (Ne.symm h))
  rw [toShell, hN]
  ext i
  fin_cases i <;>
    simp [toShellSlice, middle, focus, flip_apply, Complex.div_re, Complex.div_im] <;>
    field_simp <;> simp [normSq_apply] <;> ring

theorem ofShellSlice_toShellSlice {q : ℂ} (h : q ≠ (√3 : ℝ)) :
    ofShellSlice (toShellSlice q) = q := by
  have hd : (√3 : ℂ) - q ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h3 : (√3 : ℂ) ≠ 0 := by simp
  rw [ofShellSlice, toShellSlice, div_sub_one hd, div_add_one hd, div_eq_iff]
  · field_simp
    ring
  · rw [show (√3 : ℂ) + q + ((√3 : ℂ) - q) = 2 * √3 by ring]
    exact div_ne_zero (mul_ne_zero two_ne_zero h3) hd

theorem toShellSlice_ofShellSlice {η : ℂ} (h : η ≠ -1) :
    toShellSlice (ofShellSlice η) = η := by
  have hd : η + 1 ≠ 0 := fun e ↦ h (eq_neg_of_add_eq_zero_left e)
  have h3 : (√3 : ℂ) ≠ 0 := by simp
  rw [ofShellSlice, toShellSlice, div_eq_iff]
  · field_simp
    ring
  · rw [sub_ne_zero, ne_eq, eq_div_iff hd]
    intro e
    have : (1 : ℂ) = -1 := mul_left_cancel₀ h3 (by linear_combination e)
    norm_num at this

/-- On the plane the derivative of the changed coordinates is that of the Möbius map. -/
theorem fderiv_toShell_slicePoint {q : ℂ} (hq : q ≠ (√3 : ℝ)) (z : ℂ) :
    fderiv ℝ toShell (slicePoint q) (slicePoint z) =
      slicePoint (2 * √3 / (√3 - q) ^ 2 * z) := by
  have hd : (√3 : ℂ) - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  have hs : HasDerivAt toShellSlice (2 * √3 / (√3 - q) ^ 2) q :=
    (((hasDerivAt_id' q).const_add (√3 : ℂ)).div ((hasDerivAt_id' q).const_sub (√3 : ℂ))
      hd).congr_deriv (by ring)
  have hf : slicePoint q ≠ focus := fun e ↦ hq <| slicePoint_injective <| e.trans <| by
    ext i; fin_cases i <;> simp [focus]
  have h₁ := ((contDiffAt_toShell hf).differentiableAt (by simp)).hasFDerivAt.comp q
    slicePoint.hasFDerivAt
  have h₂ := (slicePoint.hasFDerivAt.comp q hs.complexToReal_fderiv).congr_of_eventuallyEq
    (f₁ := toShell ∘ slicePoint) (Filter.eventually_of_mem
      (isOpen_compl_singleton.mem_nhds hq) fun p hp ↦ toShell_slicePoint hp)
  simpa using DFunLike.congr_fun (h₁.unique h₂) z

theorem hasDerivAt_ofShellSlice {η : ℂ} (h : η ≠ -1) :
    HasDerivAt ofShellSlice (2 * √3 / (η + 1) ^ 2) η := by
  have hd : η + 1 ≠ 0 := fun e ↦ h (eq_neg_of_add_eq_zero_left e)
  exact ((((hasDerivAt_id' η).sub_const 1).const_mul (√3 : ℂ)).div
    ((hasDerivAt_id' η).add_const 1) hd).congr_deriv (by ring)

/-! ### The chart -/

/-- The squared distance of a lane and depth from the middle lane. -/
def laneSq (z : E3) : ℝ := z 0 ^ 2 + z 2 ^ 2

/-- The point of the shell at a lane, a height and a depth: the height is the logarithm of the
radius, lane and depth are stereographic, from the antipode of the middle point, and a negative
lane is above. -/
def chart (z : E3) : E3 :=
  (Real.exp (z 1) / (1 + laneSq z)) • !₂[1 - laneSq z, -2 * z 2, -2 * z 0]

/-- Lane, height and depth of a point of the shell. -/
def chartInv (y : E3) : E3 :=
  !₂[-(y 2) / (‖y‖ + y 0), Real.log ‖y‖, -(y 1) / (‖y‖ + y 0)]

theorem one_add_laneSq_pos (z : E3) : 0 < 1 + laneSq z := by
  unfold laneSq
  positivity

theorem norm_chart (z : E3) : ‖chart z‖ = Real.exp (z 1) := by
  have := one_add_laneSq_pos z
  have hs : ‖(!₂[1 - laneSq z, -2 * z 2, -2 * z 0] : E3)‖ = 1 + laneSq z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) this.le, norm_sq]
    simp [laneSq]
    ring
  rw [chart, norm_smul, hs, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_cancel₀ _ this.ne']

theorem norm_chart_add (z : E3) :
    ‖chart z‖ + chart z 0 = 2 * Real.exp (z 1) / (1 + laneSq z) := by
  have := one_add_laneSq_pos z
  rw [norm_chart]
  simp [chart]
  field_simp
  ring

theorem chartInv_chart (z : E3) : chartInv (chart z) = z := by
  have := one_add_laneSq_pos z
  have he := Real.exp_pos (z 1)
  rw [chartInv, norm_chart_add, norm_chart, Real.log_exp]
  ext i
  fin_cases i <;> simp [chart] <;> field_simp

theorem chart_chartInv {y : E3} (h : 0 < ‖y‖ + y 0) : chart (chartInv y) = y := by
  have hy : 0 < ‖y‖ := norm_pos_iff.2 fun e ↦ by simp [e] at h
  have hn := norm_sq y
  have hs : 1 + laneSq (chartInv y) = 2 * ‖y‖ / (‖y‖ + y 0) := by
    simp [laneSq, chartInv]
    field_simp
    linear_combination (-1 : ℝ) * hn
  have hs' : 1 - laneSq (chartInv y) = 2 * y 0 / (‖y‖ + y 0) := by
    rw [show (1 : ℝ) - laneSq (chartInv y) = 2 - (1 + laneSq (chartInv y)) by ring, hs]
    field_simp
    ring
  rw [chart, hs, hs', show chartInv y 1 = Real.log ‖y‖ from rfl, Real.exp_log hy]
  ext i
  fin_cases i <;> simp [chartInv] <;> field_simp

theorem contDiff_chart : ContDiff ℝ ∞ chart := by
  have hl : ContDiff ℝ ∞ laneSq := by unfold laneSq; fun_prop
  refine contDiff_euclidean.2 fun i ↦ ?_
  have hd : ContDiff ℝ ∞ fun z : E3 ↦ Real.exp (z 1) / (1 + laneSq z) :=
    (by fun_prop : ContDiff ℝ ∞ fun z : E3 ↦ Real.exp (z 1)).div (contDiff_const.add hl)
      fun z ↦ (one_add_laneSq_pos z).ne'
  fin_cases i <;> simp [chart] <;>
    first | exact hd.mul (by fun_prop) | exact (hd.mul (by fun_prop)).neg

theorem injective_chart : Injective chart := LeftInverse.injective chartInv_chart

theorem differentiableAt_chartInv {y : E3} (h : 0 < ‖y‖ + y 0) : DifferentiableAt ℝ chartInv y := by
  have hy : y ≠ 0 := fun e ↦ by simp [e] at h
  have hn : DifferentiableAt ℝ (fun v : E3 ↦ ‖v‖) y :=
    (contDiffAt_norm ℝ hy).differentiableAt one_ne_zero
  have hc : ∀ i : Fin 3, DifferentiableAt ℝ (fun v : E3 ↦ v i) y := fun i ↦
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).differentiableAt
  refine differentiableAt_euclidean.2 fun i ↦ ?_
  fin_cases i <;> simp [chartInv]
  · simp only [div_eq_mul_inv]
    exact (hc 2).fun_neg.fun_mul ((hn.fun_add (hc 0)).inv h.ne')
  · exact hn.log (norm_ne_zero_iff.2 hy)
  · simp only [div_eq_mul_inv]
    exact (hc 1).fun_neg.fun_mul ((hn.fun_add (hc 0)).inv h.ne')

theorem isPositiveEmbedding_chart : Skein.IsPositiveEmbedding (standardOrientation 3) chart := by
  have hbij : ∀ z, Bijective (fderiv ℝ chart z) := fun z ↦ by
    have hpos : 0 < ‖chart z‖ + chart z 0 := by
      have := one_add_laneSq_pos z
      rw [norm_chart_add]; positivity
    have e := fderiv_comp z (differentiableAt_chartInv hpos)
      (contDiff_chart.differentiable (by simp) z)
    rw [show chartInv ∘ chart = id from funext chartInv_chart, fderiv_id] at e
    have hi : Injective (fderiv ℝ chart z) := fun v w hvw ↦
      (DFunLike.congr_fun e v).trans
        ((congrArg (fderiv ℝ chartInv (chart z)) hvw).trans (DFunLike.congr_fun e w).symm)
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ chart z).toLinearMap) hi⟩
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving contDiff_chart.contMDiff
    injective_chart fun q ↦ ?_
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ ↦ (contDiff_chart.contMDiff y).of_le (by simp))
    (fun y _ ↦ by rw [Skein.Closure.differential_eq_fderiv]; exact hbij y) (mem_univ 0) ?_
    (mem_univ q)
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  have hd : HasFDerivAt chart ((ContinuousLinearMap.id ℝ E3).comp
      (((EuclideanSpace.proj 1).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) +
      ((-2 : ℝ) • (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
      ((-2 : ℝ) • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))))
      0 := by
    have hz : ∀ i : Fin 3, HasFDerivAt (fun z : E3 ↦ z i)
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) 0 := fun i ↦
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
    have hs : HasFDerivAt laneSq (0 : E3 →L[ℝ] ℝ) 0 :=
      (((hz 0).pow 2).add ((hz 2).pow 2)).congr_fderiv (by ext v; simp)
    have hc := (hz 1).exp.mul (((hasDerivAt_inv (show (1 : ℝ) + laneSq 0 ≠ 0 from
      (one_add_laneSq_pos 0).ne')).comp_hasFDerivAt (0 : E3) (hs.const_add 1)))
    have hv : HasFDerivAt (fun z : E3 ↦ (1 - laneSq z) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
        + (-2 * z 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
        + (-2 * z 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) _ 0 :=
      (((hs.const_sub 1).smul_const _).add (((hz 2).const_mul (-2)).smul_const _)).add
        (((hz 0).const_mul (-2)).smul_const _)
    refine (((hc.smul hv).congr_of_eventuallyEq (.of_forall fun z ↦ ?_))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    · ext i
      fin_cases i <;> simp [chart, div_eq_mul_inv]
    · ext i
      fin_cases i <;> simp [laneSq]
  rw [Skein.Closure.differential_eq_fderiv, hd.fderiv,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]

/-- The direction of a lane in the plane of the shell. -/
def laneDirection (u : ℝ) : ℂ := (1 + u * I) / (1 - u * I)

theorem one_sub_mul_I_ne_zero (u : ℝ) : (1 : ℂ) - u * I ≠ 0 := fun e ↦ by
  simpa using congrArg re e

theorem chart_slice (u w : ℝ) :
    chart !₂[-u, w, 0] = slicePoint (Real.exp w * laneDirection u) := by
  have h : (0 : ℝ) < 1 + u ^ 2 := by positivity
  ext i
  fin_cases i <;>
    simp [chart, laneSq, laneDirection, Complex.div_re, Complex.div_im, normSq_apply,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im] <;> field_simp <;> ring

end Canon.PantsShell

end
