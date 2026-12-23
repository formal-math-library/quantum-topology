/-
The open equatorial annulus of the shell as a Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Sutured.Models.ShellField
import Canon.Sutured.Models.ShellSutures

/-!
# The equatorial annulus

The punctured plane is mapped onto the open annulus in which the plane of the equator meets the
shell: the point `w` goes to the point of that plane in the direction of `w` at level
`(|w|² - 1) / (|w|² + 1)`.  Seen from above the annulus is oriented counterclockwise, so that the
fields of the shell are positive normals, and its two ends are at the two sutures.

## Main definitions

* `Sutured.Shell.Equator`: the punctured plane.
* `Sutured.Shell.equator`: its embedding in the shell.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Filter Manifold

noncomputable section

namespace Sutured.Shell

attribute [local instance] finrank_real_complex_fact'

/-- The punctured plane, as an open set. -/
def equatorOpens : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The punctured plane. -/
abbrev Equator : Type := equatorOpens

theorem Equator.ne_zero (w : Equator) : (w : ℂ) ≠ 0 := w.2

/-- The factor by which a point at squared distance `Q` from the origin is stretched. -/
def stretch (Q : ℝ) : ℝ := Real.sqrt ((3 * Q + 1) / ((Q + 1) * Q))

theorem stretch_pos {Q : ℝ} (h : 0 < Q) : 0 < stretch Q :=
  Real.sqrt_pos.2 (by positivity)

theorem stretch_sq {Q : ℝ} (h : 0 < Q) : stretch Q ^ 2 = (3 * Q + 1) / ((Q + 1) * Q) :=
  Real.sq_sqrt (by positivity)

theorem exists_hasDerivAt_stretch {Q : ℝ} (h : 0 < Q) :
    ∃ d, HasDerivAt stretch d Q ∧ 0 < stretch Q * (stretch Q + 2 * Q * d) := by
  have hd : DifferentiableAt ℝ (fun q : ℝ => (3 * q + 1) / ((q + 1) * q)) Q :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hs : HasDerivAt stretch
      (deriv (fun q : ℝ => (3 * q + 1) / ((q + 1) * q)) Q / (2 * stretch Q)) Q :=
    hd.hasDerivAt.sqrt (by positivity)
  refine ⟨_, hs, ?_⟩
  -- `Q · stretch² = (3 Q + 1) / (Q + 1)` increases with `Q`.
  have h1 := (hasDerivAt_id Q).mul (hs.pow 2)
  have h2 : HasDerivAt (fun q : ℝ => (3 * q + 1) / (q + 1)) (2 / (Q + 1) ^ 2) Q := by
    refine ((((hasDerivAt_id Q).const_mul 3).add_const 1).div ((hasDerivAt_id Q).add_const 1)
      (by simp; positivity)).congr_deriv ?_
    simp
    ring
  have h3 := h1.unique (h2.congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioi.mem_nhds h] with q hq
    simp only [Pi.mul_apply, Pi.pow_apply, id]
    rw [stretch_sq (show (0 : ℝ) < q from hq)]
    field_simp [show q ≠ 0 from ne_of_gt hq])
  set d := deriv (fun q : ℝ => (3 * q + 1) / ((q + 1) * q)) Q / (2 * stretch Q)
  have h4 : 0 < 2 / (Q + 1) ^ 2 := by positivity
  rw [← h3] at h4
  simp only [id, Pi.pow_apply, one_mul] at h4
  refine h4.trans_eq ?_
  ring

/-- The vector of the plane of the equator with the coordinates of a complex number. -/
def flat : ℂ →L[ℝ] Space :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

theorem flat_apply (z : ℂ) : flat z = !₂[z.re, z.im, 0] := by
  ext i
  fin_cases i <;> simp [flat]

theorem norm_sq_flat (z : ℂ) : ‖flat z‖ ^ 2 = Complex.normSq z := by
  rw [flat_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.normSq_apply]
  simp [sq]

/-- The point of space at the parameter `z` of the equatorial annulus. -/
def equatorPoint (z : ℂ) : Space := stretch (Complex.normSq z) • flat z

theorem norm_sq_equatorPoint {z : ℂ} (hz : z ≠ 0) :
    ‖equatorPoint z‖ ^ 2 = (3 * Complex.normSq z + 1) / (Complex.normSq z + 1) := by
  have h := Complex.normSq_pos.2 hz
  rw [equatorPoint, norm_smul, mul_pow, norm_sq_flat, Real.norm_eq_abs, sq_abs, stretch_sq h]
  field_simp

theorem equatorPoint_ne_zero {z : ℂ} (hz : z ≠ 0) : equatorPoint z ≠ 0 := fun h => by
  have := norm_sq_equatorPoint hz
  rw [h, norm_zero, zero_pow two_ne_zero] at this
  have h0 := Complex.normSq_nonneg z
  exact absurd this.symm (ne_of_gt (by positivity))

theorem level_equatorPoint {z : ℂ} (hz : z ≠ 0) :
    level (equatorPoint z) = (Complex.normSq z - 1) / (Complex.normSq z + 1) := by
  have h := Complex.normSq_nonneg z
  rw [level, norm_sq_equatorPoint hz, eq_div_iff (by linarith), sub_mul,
    div_mul_cancel₀ _ (by linarith)]
  ring

theorem level_equatorPoint_mem {z : ℂ} (hz : z ≠ 0) :
    level (equatorPoint z) ∈ Ioo (-1 : ℝ) 1 := by
  have h := Complex.normSq_pos.2 hz
  rw [level_equatorPoint hz, mem_Ioo, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> linarith

theorem equatorPoint_mem {z : ℂ} (hz : z ≠ 0) : equatorPoint z ∈ carrier := by
  have h := level_equatorPoint_mem hz
  show 0 ≤ gauge _
  rw [gauge]
  nlinarith [h.1, h.2]

/-- The equatorial annulus in the shell. -/
def equator (w : Equator) : Shell := mk (equatorPoint w) (equatorPoint_mem w.ne_zero)

theorem val_equator (w : Equator) : (equator w).val = equatorPoint w := rfl

theorem level_equator (w : Equator) :
    level (equator w).val = (Complex.normSq w - 1) / (Complex.normSq w + 1) :=
  level_equatorPoint w.ne_zero

theorem equator_mem_interior (w : Equator) : equator w ∈ (𝓡∂ 3).interior Shell :=
  (mem_interior_iff _).2 (level_equatorPoint_mem w.ne_zero)

theorem axial_equator (w : Equator) : axial (equator w).val = 0 := by
  simp [axial, dirCoord, val_equator, equatorPoint, flat_apply]

/-- The annulus lies at height zero. -/
theorem height_equator (w : Equator) : height (equator w) = 0 :=
  (height_eq_zero_iff _).2 (axial_equator w)

/-- The direction of a point of the annulus is that of its parameter. -/
theorem dirCoord_zero_equator (w : Equator) :
    dirCoord 0 (equator w).val = (w : ℂ).re / ‖(w : ℂ)‖ := by
  have h := Complex.normSq_pos.2 w.ne_zero
  have hn : ‖flat (w : ℂ)‖ = ‖(w : ℂ)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((norm_sq_flat _).trans (Complex.normSq_eq_norm_sq _))
  rw [dirCoord, val_equator, equatorPoint, norm_smul, hn, Real.norm_of_nonneg (stretch_pos h).le]
  simp [flat_apply, mul_div_mul_left _ _ (stretch_pos h).ne']

theorem dirCoord_one_equator (w : Equator) :
    dirCoord 1 (equator w).val = (w : ℂ).im / ‖(w : ℂ)‖ := by
  have h := Complex.normSq_pos.2 w.ne_zero
  have hn : ‖flat (w : ℂ)‖ = ‖(w : ℂ)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((norm_sq_flat _).trans (Complex.normSq_eq_norm_sq _))
  rw [dirCoord, val_equator, equatorPoint, norm_smul, hn, Real.norm_of_nonneg (stretch_pos h).le]
  simp [flat_apply, mul_div_mul_left _ _ (stretch_pos h).ne']

theorem contDiffAt_equatorPoint {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ equatorPoint z := by
  have h := Complex.normSq_pos.2 hz
  have hq : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  refine ContDiffAt.smul (f := fun z : ℂ => stretch (Complex.normSq z)) (g := fun z : ℂ => flat z)
    ?_ flat.contDiff.contDiffAt
  exact (((contDiffAt_const.mul hq.contDiffAt).add contDiffAt_const).div
    ((hq.contDiffAt.add contDiffAt_const).mul hq.contDiffAt) (mul_pos (by linarith) h).ne').sqrt
    (div_pos (by linarith) (mul_pos (by linarith) h)).ne'

theorem contMDiff_equator : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ equator :=
  contMDiff_mk fun w => ((contDiffAt_equatorPoint w.ne_zero).contMDiffAt).comp w
    contMDiff_subtype_val.contMDiffAt

theorem mvfderiv_val_equator (w : Equator) (v : ℂ) :
    mvfderiv (𝓡∂ 3) val (equator w) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equator w v) =
      fderiv ℝ equatorPoint (w : ℂ) v := by
  have h1 := mvfderiv_comp_mfderiv ((contMDiff_val (equator w)).mdifferentiableAt (by simp))
    ((contMDiff_equator w).mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (equatorPoint ∘ (Subtype.val : Equator → ℂ)) w =
      fderiv ℝ equatorPoint (w : ℂ) := by
    rw [mfderiv_comp w ((contDiffAt_equatorPoint w.ne_zero).differentiableAt
        (by simp)).mdifferentiableAt
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv]
    exact ContinuousLinearMap.comp_id _
  refine (congrArg (fun L => L v) h1).symm.trans ?_
  exact congrArg (fun L => L v) h2

theorem fderiv_equatorPoint {z : ℂ} {d : ℝ}
    (hd : HasDerivAt stretch d (Complex.normSq z)) (v : ℂ) :
    fderiv ℝ equatorPoint z v =
      (2 * d * (z.re * v.re + z.im * v.im)) • flat z + stretch (Complex.normSq z) • flat v := by
  have hq : HasFDerivAt (fun z : ℂ => Complex.normSq z)
      (z.re • Complex.reCLM + z.re • Complex.reCLM + (z.im • Complex.imCLM + z.im • Complex.imCLM))
      z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
      (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
  have h : HasFDerivAt equatorPoint _ z := (hd.comp_hasFDerivAt z hq).smul flat.hasFDerivAt
  rw [h.fderiv]
  simp
  rw [add_comm]
  congr 1
  ring_nf

/-- An upward vector followed by a positive basis of the plane, pushed to space, has positive
determinant. -/
theorem det_equatorPoint_pos {z : ℂ} (hz : z ≠ 0) {F : Space} (hF : 0 < F 2) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![F, fderiv ℝ equatorPoint z 1, fderiv ℝ equatorPoint z Complex.I] := by
  obtain ⟨d, hd, hpos⟩ := exists_hasDerivAt_stretch (Complex.normSq_pos.2 hz)
  rw [fderiv_equatorPoint hd, fderiv_equatorPoint hd, flat_apply,
    flat_apply, flat_apply, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]
  rw [← sub_pos]
  refine (mul_pos hF hpos).trans_eq ?_
  rw [Complex.normSq_apply]
  ring

/-- The annulus is positively oriented: a field of the shell followed by a positive basis of the
plane is a positive basis. -/
theorem positive_equator (a b : ℝ) (w : Equator) :
    IsPositiveFrame orientation (equator w)
      ![field a b (equator w), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equator w (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equator w Complex.I] := by
  refine isPositiveFrame_of_det_pos _ ?_
  set F := ambientField a b (equator w).val
  have hF : 0 < F 2 := by
    have hx := equatorPoint_ne_zero w.ne_zero
    simp only [F, ambientField_apply, axial_equator]
    simpa [val_equator, equatorPoint, flat_apply] using norm_pos_iff.2 hx
  have e : (fun i => mvfderiv (𝓡∂ 3) val (equator w)
      (![field a b (equator w), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equator w (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equator w Complex.I] i)) =
      ![F, fderiv ℝ equatorPoint (w : ℂ) 1, fderiv ℝ equatorPoint (w : ℂ) Complex.I] := by
    funext i
    fin_cases i
    exacts [mvfderiv_field a b _, mvfderiv_val_equator w 1, mvfderiv_val_equator w Complex.I]
  rw [e]
  exact det_equatorPoint_pos w.ne_zero hF

theorem injective_mfderiv_equator (w : Equator) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equator w) := by
  obtain ⟨b, hb, -⟩ := positive_equator 0 0 w
  refine (injective_iff_map_eq_zero _).2 fun (v : ℂ) hv => ?_
  have hv' : v.re • (1 : ℂ) + v.im • Complex.I = v := by simp [Complex.re_add_im]
  change mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equator w v = 0 at hv
  let L : ℂ →L[ℝ] TangentSpace (𝓡∂ 3) (equator w) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equator w
  have hlin : v.re • L 1 + v.im • L Complex.I = 0 := by
    rw [← L.map_smul, ← L.map_smul, ← L.map_add, hv']; exact hv
  have h1 : b (Fin.cast finrank_euclideanSpace_fin.symm 1) = L 1 :=
    (hb (Fin.cast finrank_euclideanSpace_fin.symm 1)).trans (by simp; rfl)
  have h2 : b (Fin.cast finrank_euclideanSpace_fin.symm 2) = L Complex.I :=
    (hb (Fin.cast finrank_euclideanSpace_fin.symm 2)).trans (by simp; rfl)
  rw [← h1, ← h2] at hlin
  have := congrArg b.repr hlin
  simp only [map_add, map_smul, Basis.repr_self, map_zero] at this
  have r := congrArg (fun f => f (Fin.cast finrank_euclideanSpace_fin.symm 1)) this
  have i := congrArg (fun f => f (Fin.cast finrank_euclideanSpace_fin.symm 2)) this
  simp [Fin.ext_iff] at r i
  exact Complex.ext r i

/-- A left inverse of the annulus. -/
def equatorInv (p : Shell) : ℂ :=
  (Real.sqrt ((1 + level p.val) / (1 - level p.val) / (p.val 0 ^ 2 + p.val 1 ^ 2))) •
    (⟨p.val 0, p.val 1⟩ : ℂ)

theorem equatorInv_equator (w : Equator) : equatorInv (equator w) = w := by
  have h := Complex.normSq_pos.2 w.ne_zero
  have hg := stretch_pos h
  have hQ : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = Complex.normSq w := by
    rw [Complex.normSq_apply]; ring
  set Q := Complex.normSq (w : ℂ)
  have h0 : (equator w).val 0 ^ 2 + (equator w).val 1 ^ 2 = stretch Q ^ 2 * Q := by
    have e0 : (equator w).val 0 = stretch Q * (w : ℂ).re := by
      simp [val_equator, equatorPoint, flat_apply, Q]
    have e1 : (equator w).val 1 = stretch Q * (w : ℂ).im := by
      simp [val_equator, equatorPoint, flat_apply, Q]
    rw [e0, e1]
    linear_combination stretch Q ^ 2 * hQ
  have h1 : (1 + level (equator w).val) / (1 - level (equator w).val) = Q := by
    rw [level_equator, one_add_div (by linarith : Q + 1 ≠ 0), one_sub_div (by linarith : Q + 1 ≠ 0),
      div_div_div_cancel_right₀ (by linarith : Q + 1 ≠ 0),
      show Q + 1 + (Q - 1) = 2 * Q by ring, show Q + 1 - (Q - 1) = (2 : ℝ) by ring,
      mul_div_cancel_left₀ _ two_ne_zero]
  rw [equatorInv, h0, h1, show Q / (stretch Q ^ 2 * Q) = (stretch Q)⁻¹ ^ 2 by field_simp,
    Real.sqrt_sq (inv_nonneg.2 hg.le)]
  apply Complex.ext <;> simp [val_equator, equatorPoint, flat_apply, Q, ← mul_assoc,
    inv_mul_cancel₀ hg.ne']

theorem isEmbedding_equator : Topology.IsEmbedding equator := by
  have hr : ∀ p : range equator, level p.1.val < 1 ∧ 0 < p.1.val 0 ^ 2 + p.1.val 1 ^ 2 := by
    rintro ⟨_, w, rfl⟩
    refine ⟨(level_equatorPoint_mem w.ne_zero).2, ?_⟩
    have hx := pow_pos (norm_pos_iff.2 (equatorPoint_ne_zero w.ne_zero)) 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hx
    simpa [val_equator, equatorPoint, flat_apply, mul_pow, sq_abs] using hx
  let e : Equator ≃ₜ range equator :=
    { toFun := fun w => ⟨equator w, mem_range_self w⟩
      invFun := fun p => ⟨equatorInv p.1, by
        obtain ⟨_, w, rfl⟩ := p
        rw [equatorInv_equator]
        exact w.2⟩
      left_inv := fun w => Subtype.ext (equatorInv_equator w)
      right_inv := by
        rintro ⟨_, w, rfl⟩
        exact Subtype.ext (congrArg equator (Subtype.ext (equatorInv_equator w)))
      continuous_toFun := contMDiff_equator.continuous.subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hv : Continuous fun p : range equator => p.1.val :=
          continuous_val.comp continuous_subtype_val
        have hc : ∀ i : Fin 3, Continuous fun p : range equator => p.1.val i := fun i =>
          (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp hv
        have hl : Continuous fun p : range equator => level p.1.val :=
          contDiff_level.continuous.comp hv
        have hm : Continuous fun v : ℝ × ℝ => (⟨v.1, v.2⟩ : ℂ) :=
          Complex.equivRealProdCLM.symm.continuous
        refine Continuous.smul (f := fun p : range equator => Real.sqrt
          ((1 + level p.1.val) / (1 - level p.1.val) / (p.1.val 0 ^ 2 + p.1.val 1 ^ 2))) ?_
          (hm.comp ((hc 0).prodMk (hc 1)))
        refine (((continuous_const.add hl).div (continuous_const.sub hl) fun p => ?_).div
          (((hc 0).pow 2).add ((hc 1).pow 2)) fun p => ?_).sqrt
        exacts [(sub_pos.2 (hr p).1).ne', (hr p).2.ne'] }
  exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding

/-- The annulus is the zero level of the height in the interior of the shell. -/
theorem range_equator : range equator = {p | p ∈ (𝓡∂ 3).interior Shell ∧ height p = 0} := by
  refine subset_antisymm ?_ fun p hp => ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨equator_mem_interior w, height_equator w⟩
  obtain ⟨hi, hh⟩ := hp
  obtain ⟨hl, hl'⟩ := (mem_interior_iff p).1 hi
  have hn := norm_val_pos p
  have h2 : p.val 2 = 0 := by
    have := (height_eq_zero_iff p).1 hh
    simpa [axial, dirCoord, hn.ne'] using this
  have hs : p.val 0 ^ 2 + p.val 1 ^ 2 = ‖p.val‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [h2, sq_abs]
  set Q := (1 + level p.val) / (1 - level p.val) with hQ
  have hQpos : 0 < Q := div_pos (by linarith) (by linarith)
  have hk : 0 < Q / ‖p.val‖ ^ 2 := by positivity
  set k := Real.sqrt (Q / ‖p.val‖ ^ 2) with hk'
  have hkpos : 0 < k := Real.sqrt_pos.2 hk
  have hQ' : Complex.normSq (equatorInv p) = Q := by
    rw [equatorInv, hs, ← hQ, ← hk', Complex.normSq_apply]
    simp
    have := Real.sq_sqrt hk.le
    rw [← hk'] at this
    field_simp at this
    linear_combination this + k ^ 2 * hs
  have hne : equatorInv p ≠ 0 := fun h => by
    rw [h, map_zero] at hQ'
    exact hQpos.ne hQ'
  refine ⟨⟨equatorInv p, hne⟩, Shell.ext ?_⟩
  have hsk : stretch Q * k = 1 := by
    rw [hk', stretch, ← Real.sqrt_mul (by positivity), Real.sqrt_eq_one]
    have hn2 : ‖p.val‖ ^ 2 = (3 * Q + 1) / (Q + 1) := by
      have : 1 - level p.val ≠ 0 := by linarith
      rw [hQ]
      field_simp
      rw [level]
      ring
    rw [hn2]
    field_simp
  show stretch (Complex.normSq (equatorInv p)) • flat (equatorInv p) = p.val
  rw [hQ', equatorInv, hs, ← hQ, ← hk', flat.map_smul, smul_smul, hsk, one_smul, flat_apply]
  ext i
  fin_cases i <;> simp [h2]

/-- The point of the annulus in the direction `u` at the distance `exp t`. -/
def equatorRay (u : Circle) (t : ℝ) : Equator :=
  ⟨Real.exp t • (u : ℂ), smul_ne_zero (Real.exp_pos t).ne' (Circle.coe_ne_zero u)⟩

theorem coe_equatorRay (u : Circle) (t : ℝ) :
    (equatorRay u t : ℂ) = Real.exp t • (u : ℂ) := rfl

theorem continuous_equatorRay (u : Circle) : Continuous (equatorRay u) :=
  (Real.continuous_exp.smul continuous_const).subtype_mk _

theorem val_equator_ray (u : Circle) (t : ℝ) :
    (equator (equatorRay u t)).val =
      Real.sqrt ((3 * Real.exp t ^ 2 + 1) / (Real.exp t ^ 2 + 1)) • flat (u : ℂ) := by
  have hq : Complex.normSq (Real.exp t • (u : ℂ)) = Real.exp t ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_smul, Circle.norm_coe,
      Real.norm_of_nonneg (Real.exp_pos t).le, mul_one]
  rw [val_equator, coe_equatorRay, equatorPoint, hq, flat.map_smul, smul_smul]
  congr 1
  have h := pow_pos (Real.exp_pos t) 2
  refine (Real.sqrt_eq_iff_eq_sq (by positivity)
    (mul_nonneg (stretch_pos h).le (Real.exp_pos t).le) |>.2 ?_).symm
  rw [mul_pow, stretch_sq h]
  field_simp

theorem tendsto_equatorRay_atTop (u : Circle) :
    Tendsto (fun t => equator (equatorRay u t)) atTop (𝓝 (collar 0 (u, 0))) := by
  refine isEmbedding_val.tendsto_nhds_iff.2 ?_
  have h : Tendsto (fun t : ℝ => Real.sqrt ((3 * Real.exp t ^ 2 + 1) / (Real.exp t ^ 2 + 1))) atTop
      (𝓝 (Real.sqrt 3)) := by
    have h0 : Tendsto (fun t : ℝ => (Real.exp t ^ 2 + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
        ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_exp_atTop))
    have := ((h0.const_mul 2).const_sub 3).sqrt
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun t => congrArg Real.sqrt ?_
    field_simp
    ring
  have e : val (collar 0 (u, 0)) = Real.sqrt 3 • flat (u : ℂ) := by
    show collarPoint 0 (u, 0) = _
    ext i
    fin_cases i <;> simp [collarPoint, Sutured.Test.bandPoint, flat_apply, radius, turned]
  rw [e]
  exact (h.smul_const _).congr fun t => (val_equator_ray u t).symm

theorem tendsto_equatorRay_atBot (u : Circle) :
    Tendsto (fun t => equator (equatorRay u t)) atBot (𝓝 (collar 1 (u⁻¹, 0))) := by
  refine isEmbedding_val.tendsto_nhds_iff.2 ?_
  have h : Tendsto (fun t : ℝ => Real.sqrt ((3 * Real.exp t ^ 2 + 1) / (Real.exp t ^ 2 + 1))) atBot
      (𝓝 1) := by
    have := (((Real.tendsto_exp_atBot.pow 2).const_mul 3).add_const 1).div
      ((Real.tendsto_exp_atBot.pow 2).add_const 1) (by norm_num)
    have := this.sqrt
    simpa using this
  have e : val (collar 1 (u⁻¹, 0)) = (1 : ℝ) • flat (u : ℂ) := by
    show collarPoint 1 (u⁻¹, 0) = _
    ext i
    fin_cases i <;> simp [collarPoint, Sutured.Test.bandPoint, flat_apply, radius, turned]
  rw [e]
  exact (h.smul_const _).congr fun t => (val_equator_ray u t).symm

/-- A set of the annulus that contains the far end of a ray reaches the boundary of the shell. -/
theorem closure_meets_boundary_of_atTop {A : Set Equator} (u : Circle)
    (h : ∀ᶠ t in atTop, equatorRay u t ∈ A) :
    (closure (equator '' A) ∩ (𝓡∂ 3).boundary Shell).Nonempty :=
  ⟨_, mem_closure_of_tendsto (tendsto_equatorRay_atTop u)
    (h.mono fun _ ht => mem_image_of_mem _ ht), collar_mem_boundary _ _⟩

/-- A set of the annulus that contains the near end of a ray reaches the boundary of the shell. -/
theorem closure_meets_boundary_of_atBot {A : Set Equator} (u : Circle)
    (h : ∀ᶠ t in atBot, equatorRay u t ∈ A) :
    (closure (equator '' A) ∩ (𝓡∂ 3).boundary Shell).Nonempty :=
  ⟨_, mem_closure_of_tendsto (tendsto_equatorRay_atBot u)
    (h.mono fun _ ht => mem_image_of_mem _ ht), collar_mem_boundary _ _⟩

end Sutured.Shell
