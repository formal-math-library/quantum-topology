import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsDomain
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Picture

/-!
# The outside of the large sphere in the shell

The unit ball is sent onto the outside of the sphere of radius four by the inversion
`v ↦ 4 v / ‖v‖²`, the origin to infinity, and then into the shell. The composite is smooth about
the whole ball, reverses the orientation, keeps the plane `y = 0` and the two half spaces beside
the plane `z = 0`, and fills with the round pants the shell.

## Main definitions

* `Canon.PantsShell.outside`.

## Main results

* `Canon.PantsShell.outside_eq_toShell`, `Canon.PantsShell.image_union_image_outside`
-/

noncomputable section

open Set Metric Function Complex
open scoped Manifold ContDiff Topology

namespace Canon.PantsShell

open RoundPants (region leftCentre rightCentre)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The denominator of the map of the outside. -/
def outsideDen (v : E3) : ℝ := 16 - 8 * √3 * v 0 + 3 * ‖v‖ ^ 2

/-- The inversion of the ball to the outside of the large sphere, seen in the shell. -/
def outside (v : E3) : E3 :=
  -middle + (2 * √3 / outsideDen v) • flip ((4 : ℝ) • v - ‖v‖ ^ 2 • focus)

/-- Its inverse. -/
def outsideInv (y : E3) : E3 :=
  (8 * √3 / (3 * ‖y - middle‖ ^ 2)) •
    (flip (y + middle) + (√3 / 6 * ‖y + middle‖ ^ 2) • focus)

theorem sqrt_three_lt_two : √(3 : ℝ) < 2 := by rw [Real.sqrt_lt] <;> norm_num

theorem outsideDen_pos {v : E3} (hv : ‖v‖ < 2) : 0 < outsideDen v := by
  have h : √3 * v 0 ≤ √3 * ‖v‖ :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (PiLp.norm_apply_le v 0)) (Real.sqrt_nonneg 3)
  have h' : 0 < 4 - √3 * ‖v‖ := by
    nlinarith [sqrt_three_lt_two, norm_nonneg v, Real.sqrt_nonneg 3]
  have hs := sqrt_three_sq
  unfold outsideDen
  nlinarith [mul_pos h' h']

theorem outside_zero : outside 0 = -middle := by simp [outside]

theorem outside_eq_toShell {v : E3} (hv : v ≠ 0) :
    outside v = toShell ((4 / ‖v‖ ^ 2) • v) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set m := ‖v‖ ^ 2 with hm'
  have hm : m ≠ 0 := pow_ne_zero _ hn
  have e : (4 / m) • v - focus = m⁻¹ • ((4 : ℝ) • v - m • focus) := by
    ext i; simp; field_simp
  have h : ‖(4 : ℝ) • v - m • focus‖ ^ 2 = m * outsideDen v := by
    rw [norm_sq, outsideDen, ← hm']
    simp [focus]
    linear_combination m ^ 2 * sqrt_three_sq + 16 * ((norm_sq v).symm.trans hm'.symm)
  rw [toShell, outside, ← hm', e, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h,
    smul_smul]
  congr 2
  field_simp

theorem outside_apply_one (v : E3) : outside v 1 = 8 * √3 / outsideDen v * v 1 := by
  simp [outside, middle, flip_apply, focus]
  ring

theorem outside_apply_two (v : E3) : outside v 2 = 8 * √3 / outsideDen v * v 2 := by
  simp [outside, middle, flip_apply, focus]
  ring

theorem outside_two_pos_iff {v : E3} (hv : ‖v‖ < 2) : 0 < outside v 2 ↔ 0 < v 2 := by
  rw [outside_apply_two]
  exact mul_pos_iff_of_pos_left (div_pos (by positivity) (outsideDen_pos hv))

theorem outside_two_nonpos_iff {v : E3} (hv : ‖v‖ < 2) : outside v 2 ≤ 0 ↔ v 2 ≤ 0 := by
  rw [← not_lt, outside_two_pos_iff hv, not_lt]

theorem norm_outside_sub_middle_sq {v : E3} (hv : ‖v‖ < 2) :
    ‖outside v - middle‖ ^ 2 = 64 / outsideDen v := by
  have hD := (outsideDen_pos hv).ne'
  rw [norm_sq]
  simp [outside, middle, flip_apply, focus]
  field_simp
  rw [outsideDen, norm_sq]
  linear_combination (32 * √3 * v 0 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
    64 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
    4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2 * (√3 ^ 2 - 3)) * sqrt_three_sq

theorem outsideInv_outside {v : E3} (hv : ‖v‖ < 2) : outsideInv (outside v) = v := by
  have hD := outsideDen_pos hv
  have hp : ‖outside v + middle‖ ^ 2 = 12 * ‖v‖ ^ 2 / outsideDen v := by
    rw [norm_sq]
    simp [outside, middle, flip_apply, focus]
    field_simp
    rw [outsideDen, norm_sq]
    linear_combination (-32 * √3 * v 0 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
      64 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
      4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2 * (√3 ^ 2 + 3)) * sqrt_three_sq
  rw [outsideInv, norm_outside_sub_middle_sq hv, hp,
    show outside v + middle = (2 * √3 / outsideDen v) • flip ((4 : ℝ) • v - ‖v‖ ^ 2 • focus) by
      rw [outside]; abel, map_smul, flip_flip]
  ext i
  fin_cases i <;> simp [focus] <;> field_simp
  · linear_combination (384 * v 0) * sqrt_three_sq
  · linear_combination (64 * v 1) * sqrt_three_sq
  · linear_combination (64 * v 2) * sqrt_three_sq

theorem contDiffAt_outside {v : E3} (hv : ‖v‖ < 2) : ContDiffAt ℝ ∞ outside v := by
  have hs : ContDiffAt ℝ ∞ (fun w : E3 ↦ ‖w‖ ^ 2) v := (contDiff_norm_sq ℝ).contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun w : E3 ↦ w 0) v :=
    (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  exact contDiffAt_const.add ((contDiffAt_const.div ((contDiffAt_const.sub
    (contDiffAt_const.mul hc)).add (contDiffAt_const.mul hs)) (outsideDen_pos hv).ne').smul
      (flip.contDiff.contDiffAt.comp v ((contDiffAt_id.const_smul (4 : ℝ)).sub
        (hs.smul contDiffAt_const))))

theorem injOn_outside : InjOn outside (ball 0 2) := fun v hv w hw h ↦ by
  rw [mem_ball_zero_iff] at hv hw
  rw [← outsideInv_outside hv, h, outsideInv_outside hw]

theorem bijective_fderiv_outside {v : E3} (hv : ‖v‖ < 2) :
    Bijective (fderiv ℝ outside v) := by
  have hne : ‖outside v - middle‖ ^ 2 ≠ 0 := by
    rw [norm_outside_sub_middle_sq hv]; exact (div_pos (by norm_num) (outsideDen_pos hv)).ne'
  have hs : DifferentiableAt ℝ outsideInv (outside v) := by
    have h₁ : ContDiffAt ℝ ∞ (fun y : E3 ↦ ‖y - middle‖ ^ 2) (outside v) :=
      (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
    have h₂ : ContDiffAt ℝ ∞ (fun y : E3 ↦ ‖y + middle‖ ^ 2) (outside v) :=
      (contDiffAt_id.add contDiffAt_const).norm_sq ℝ
    exact ((contDiffAt_const.div (contDiffAt_const.mul h₁) (mul_ne_zero three_ne_zero hne)).smul
      ((flip.contDiff.contDiffAt.comp _ (contDiffAt_id.add contDiffAt_const)).add
        ((contDiffAt_const.mul h₂).smul contDiffAt_const))).differentiableAt (by simp)
  have he : outsideInv ∘ outside =ᶠ[𝓝 v] id :=
    ((isOpen_lt continuous_norm continuous_const).eventually_mem hv).mono
      fun w hw ↦ outsideInv_outside hw
  have e := (fderiv_comp v hs ((contDiffAt_outside hv).differentiableAt (by simp))).symm.trans
    he.fderiv_eq
  rw [fderiv_id] at e
  have hi : Injective (fderiv ℝ outside v) := fun a b hab ↦
    (DFunLike.congr_fun e a).symm.trans
      ((congrArg (fderiv ℝ outsideInv (outside v)) hab).trans (DFunLike.congr_fun e b))
  exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ outside v).toLinearMap) hi⟩

/-- It reverses the orientation. -/
theorem preservesOrientationAt_outside {v : E3} (hv : ‖v‖ < 2) :
    PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) outside v := by
  have hb : ∀ w : E3, ‖w‖ < 2 → Bijective (differential (𝓡 3) (𝓡 3) outside w) := fun w hw ↦ by
    rw [Skein.Closure.differential_eq_fderiv]; exact bijective_fderiv_outside hw
  refine PreservesOrientationAt.of_isPreconnected (x := 0) (convex_ball (0 : E3) 2).isPreconnected
    (fun w hw ↦ ((contDiffAt_outside (mem_ball_zero_iff.1 hw)).of_le (by simp)).contMDiffAt)
    (fun w hw ↦ hb w (mem_ball_zero_iff.1 hw)) (mem_ball_self two_pos) ?_ (mem_ball_zero_iff.2 hv)
  refine (preservesOrientationAt_or_neg (hb 0 (by simp))).resolve_left fun h ↦ ?_
  have h' := (preservesOrientation_self_iff_det_pos _ _).1 h
  have hd : HasFDerivAt outside ((√3 / 2) • flip) 0 := by
    have hn : HasFDerivAt (fun w : E3 ↦ ‖w‖ ^ 2) (0 : E3 →L[ℝ] ℝ) 0 :=
      ((hasFDerivAt_id (0 : E3)).norm_sq).congr_fderiv (by ext; simp)
    have hc : HasFDerivAt (fun w : E3 ↦ w 0) (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt
    have hD : HasFDerivAt outsideDen _ 0 :=
      ((hc.const_mul (8 * √3)).const_sub 16).add (hn.const_mul 3)
    have h0 : outsideDen 0 = 16 := by simp [outsideDen]
    have hF := (((hasDerivAt_inv (by rw [h0]; norm_num : outsideDen 0 ≠ 0)).comp_hasFDerivAt
      (0 : E3) hD).const_mul (2 * √3)).smul (flip.hasFDerivAt.comp (0 : E3)
        (((hasFDerivAt_id (0 : E3)).const_smul (4 : ℝ)).sub (hn.smul_const focus)))
    refine (hF.const_add (-middle)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [h0, smul_smul]
    congr 1
    ring
  rw [Skein.Closure.differential_eq_fderiv, hd.fderiv,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    at h'
  simp [LinearMap.toMatrix_apply, flip_apply] at h'
  have : (0 : ℝ) < √3 := by positivity
  nlinarith [pow_pos this 3]

theorem outside_slicePoint {q : ℂ} (h0 : q ≠ 0) (h : ‖q‖ < 2) :
    outside (slicePoint q) = slicePoint (toShellSlice (4 / starRingEnd ℂ q)) := by
  have e : ((4 : ℝ) / ‖slicePoint q‖ ^ 2) • slicePoint q = slicePoint (4 / starRingEnd ℂ q) := by
    rw [norm_slicePoint, ← map_smul]
    congr 1
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj']
    have : starRingEnd ℂ q ≠ 0 := by simpa using h0
    push_cast
    field_simp
  rw [outside_eq_toShell fun e ↦ h0 (slicePoint_injective (e.trans slicePoint.map_zero.symm)), e,
    toShell_slicePoint fun e' ↦ ?_]
  have h1 := congrArg (fun z : ℂ ↦ ‖z‖) e'
  simp only [norm_div, Complex.norm_ofNat, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 3)] at h1
  rw [div_eq_iff (norm_ne_zero_iff.2 h0)] at h1
  nlinarith [sqrt_three_lt_two, norm_nonneg q, Real.sqrt_nonneg 3]

/-- In the plane the field to the left of a vector goes to the field to the right of its image. -/
theorem fderiv_outside_planeFraming {v : E3} (hv : ‖v‖ < 2) (h0 : v ≠ 0) (h1 : v 1 = 0) {w : E3}
    (hw : w 1 = 0) :
    fderiv ℝ outside v (planeFraming w) = -planeFraming (fderiv ℝ outside v w) := by
  obtain ⟨q, rfl⟩ : ∃ q, slicePoint q = v := ⟨_, slicePoint_sliceCoord h1⟩
  obtain ⟨z, rfl⟩ : ∃ z, slicePoint z = w := ⟨_, slicePoint_sliceCoord hw⟩
  have hq : q ≠ 0 := fun e ↦ h0 (by rw [e, map_zero])
  rw [norm_slicePoint] at hv
  have hc : starRingEnd ℂ q ≠ 0 := by simpa using hq
  have hne : (√3 : ℂ) - 4 / starRingEnd ℂ q ≠ 0 := fun e ↦ by
    have h1 := congrArg (fun z : ℂ ↦ ‖z‖) (sub_eq_zero.1 e)
    simp only [norm_div, Complex.norm_ofNat, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3)] at h1
    rw [eq_div_iff (norm_ne_zero_iff.2 hq)] at h1
    nlinarith [sqrt_three_lt_two, norm_nonneg q, Real.sqrt_nonneg 3]
  have hg : ∃ g' : ℂ, HasDerivAt (fun u ↦ toShellSlice (4 / u)) g' (starRingEnd ℂ q) :=
    ⟨_, ((((hasDerivAt_inv hc).const_mul (4 : ℂ)).const_add (√3 : ℂ)).div
      (((hasDerivAt_inv hc).const_mul (4 : ℂ)).const_sub (√3 : ℂ))
        (by simpa [div_eq_mul_inv] using hne)).congr_of_eventuallyEq
          (.of_forall fun u ↦ by simp [toShellSlice, div_eq_mul_inv])⟩
  obtain ⟨g', hg⟩ := hg
  have h₂ : HasFDerivAt (fun u ↦ slicePoint (toShellSlice (4 / starRingEnd ℂ u))) _ q :=
    slicePoint.hasFDerivAt.comp q (hg.complexToReal_fderiv.comp q
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt)
  have hmem : ∀ᶠ u in 𝓝 q, u ≠ 0 ∧ ‖u‖ < 2 :=
    (isOpen_ne.eventually_mem hq).and
      ((isOpen_lt continuous_norm continuous_const).eventually_mem hv)
  have h₁ := ((contDiffAt_outside (v := slicePoint q) (by simpa using hv)).differentiableAt
    (by simp)).hasFDerivAt.comp q slicePoint.hasFDerivAt
  have key : ∀ u : ℂ, fderiv ℝ outside (slicePoint q) (slicePoint u) =
      slicePoint (g' * starRingEnd ℂ u) := fun u ↦ by
    simpa using DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq
      (hmem.mono fun u hu ↦ outside_slicePoint hu.1 hu.2))) u
  have hp : ∀ u : ℂ, planeFraming (slicePoint u) = slicePoint (I * u) := fun u ↦ by
    ext i; fin_cases i <;> simp [planeFraming]
  rw [hp, key, key, hp, ← map_neg, (starRingEnd ℂ).map_mul, Complex.conj_I]
  congr 1
  ring

/-! ### The shell -/

/-- The two small spheres are the ends of the shell. -/
theorem toShell_mem_shellRegion_iff {p : E3} (h : p ≠ focus) :
    toShell p ∈ shellRegion ↔ 1 ≤ ‖p - leftCentre‖ ∧ 1 ≤ ‖p - rightCentre‖ := by
  have hN : 0 < ‖p - focus‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 h)
    positivity
  have hs := sqrt_three_sq
  have hk : (0 : ℝ) < 2 - √3 := sub_pos.2 sqrt_three_lt_two
  have hK : (0 : ℝ) < 2 + √3 := by positivity
  have hb : (0 : ℝ) < 2 * √3 * (2 - √3) := by positivity
  have hb' : (0 : ℝ) < 2 * √3 * (2 + √3) := by positivity
  have hT := norm_toShell_sq h
  set c := ‖toShell p‖ ^ 2 with hc
  have key : (c - (2 - √3) ^ 2) * ‖p - focus‖ ^ 2 =
      2 * √3 * (2 - √3) * (‖p - leftCentre‖ ^ 2 - 1) := by
    rw [sub_mul, hT, RoundPants.norm_sq_sub_leftCentre, norm_sq, norm_sq]
    simp [focus]
    linear_combination (2 * p 0 * √3 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) + 4 * √3 - √3 ^ 2) * hs
  have key' : ((2 + √3) ^ 2 - c) * ‖p - focus‖ ^ 2 =
      2 * √3 * (2 + √3) * (‖p - rightCentre‖ ^ 2 - 1) := by
    rw [sub_mul, hT, RoundPants.norm_sq_sub_rightCentre, norm_sq, norm_sq]
    simp [focus]
    linear_combination (4 * √3 - 2 * p 0 * √3 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) + √3 ^ 2) * hs
  rw [shellRegion, mem_ofPred_eq, mem_Icc, ← sq_le_sq₀ hk.le (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg _) hK.le, ← hc, ← one_le_sq_iff₀ (norm_nonneg (p - leftCentre)),
    ← one_le_sq_iff₀ (norm_nonneg (p - rightCentre))]
  refine and_congr ?_ ?_
  · rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hN, key, mul_nonneg_iff_of_pos_left hb,
      sub_nonneg]
  · rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hN, key', mul_nonneg_iff_of_pos_left hb',
      sub_nonneg]

private theorem far_from_centres {p : E3} (h : 4 ≤ ‖p‖) :
    1 ≤ ‖p - leftCentre‖ ∧ 1 ≤ ‖p - rightCentre‖ := by
  have h1 := norm_le_insert' p leftCentre
  have h2 := norm_le_insert' p rightCentre
  constructor <;> linarith [RoundPants.norm_leftCentre, RoundPants.norm_rightCentre]

theorem norm_middle : ‖middle‖ = 1 := by
  simp [middle, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The round pants and the outside fill the shell. -/
theorem image_union_image_outside :
    toShell '' region ∪ outside '' closedBall 0 1 = shellRegion := by
  ext y
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨v, hv, rfl⟩)
    · obtain ⟨-, h1, h2⟩ := RoundPants.mem_region.1 hp
      exact (toShell_mem_shellRegion_iff (ne_focus_of_one_le h2)).2 ⟨h1, h2⟩
    · rw [mem_closedBall_zero_iff] at hv
      rcases eq_or_ne v 0 with rfl | h0
      · rw [outside_zero, shellRegion, mem_ofPred_eq, norm_neg, norm_middle]
        constructor <;> nlinarith [sqrt_three_lt_two, sqrt_three_sq, Real.sqrt_nonneg 3]
      have hn := norm_pos_iff.2 h0
      have h4 : 4 ≤ ‖(4 / ‖v‖ ^ 2) • v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          show 4 / ‖v‖ ^ 2 * ‖v‖ = 4 / ‖v‖ by field_simp, le_div_iff₀ hn]
        linarith
      obtain ⟨h1, h2⟩ := far_from_centres h4
      rw [outside_eq_toShell h0]
      exact (toShell_mem_shellRegion_iff (ne_focus_of_one_le h2)).2 ⟨h1, h2⟩
  · intro hy
    rcases eq_or_ne y (-middle) with rfl | hm
    · exact Or.inr ⟨0, mem_closedBall_self zero_le_one, outside_zero⟩
    have hp : ofShell y ≠ focus := fun e ↦ hm <| by
      rw [← toShell_ofShell y, e]; simp [toShell]
    rw [← toShell_ofShell y] at hy
    obtain ⟨h1, h2⟩ := (toShell_mem_shellRegion_iff hp).1 hy
    rcases le_or_gt ‖ofShell y‖ 4 with h | h
    · exact Or.inl ⟨_, RoundPants.mem_region.2 ⟨h, h1, h2⟩, toShell_ofShell y⟩
    · set p := ofShell y
      have hp0 : 0 < ‖p‖ := by linarith
      have hv : ‖(4 / ‖p‖ ^ 2) • p‖ = 4 / ‖p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp
      refine Or.inr ⟨(4 / ‖p‖ ^ 2) • p, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, hv, div_le_one hp0]
        exact h.le
      · rw [outside_eq_toShell (norm_pos_iff.1 (hv ▸ by positivity)), hv, smul_smul,
          show 4 / (4 / ‖p‖) ^ 2 * (4 / ‖p‖ ^ 2) = (1 : ℝ) by field_simp, one_smul,
          toShell_ofShell]

/-- They meet only in the large sphere. -/
theorem eq_of_toShell_eq_outside {p v : E3} (hp : p ∈ region) (hv : ‖v‖ ≤ 1)
    (h : toShell p = outside v) : ‖v‖ = 1 ∧ p = (4 : ℝ) • v := by
  obtain ⟨h4, -, h2⟩ := RoundPants.mem_region.1 hp
  have h0 : v ≠ 0 := fun e ↦ ne_neg_middle_toShell (ne_focus_of_one_le h2)
    (h.trans (by rw [e, outside_zero]))
  have hn := norm_pos_iff.2 h0
  rw [outside_eq_toShell h0] at h
  have e := injective_toShell h
  have h4' : ‖p‖ = 4 / ‖v‖ := by
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  rw [h4', div_le_iff₀ hn] at h4
  have h1 : ‖v‖ = 1 := by linarith
  exact ⟨h1, by rw [e, h1]; norm_num⟩

end Canon.PantsShell

end
