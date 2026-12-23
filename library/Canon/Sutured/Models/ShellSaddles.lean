/-
The two zeros of the fields on the shell.
-/
import Canon.Sutured.Diagram
import Canon.Sutured.Models.ShellField

/-!
# The zeros of the fields on the shell

Near the pole `σ = ±1` of the middle sphere the stereographic coordinates of the direction from
the opposite pole together with the level are coordinates in which the fields are linear: the
direction coordinates decay at the rate `σ` and the level grows at that rate.  So the south pole
is a zero of index one below the level zero of the height and the north pole one of index two
above it.

## Main results

* `Sutured.Shell.isLowerSaddle_southPole`, `Sutured.Shell.isUpperSaddle_northPole`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.Shell

/-- Stereographic coordinates of the direction and the level. -/
def poleCoord (σ : ℝ) (x : Space) : Space :=
  !₂[dirCoord 0 x / (1 + σ * axial x), dirCoord 1 x / (1 + σ * axial x), level x]

/-- The inverse of `poleCoord`. -/
def poleCoordInv (σ : ℝ) (y : Space) : Space :=
  (Real.sqrt (2 + y 2) / (1 + y 0 ^ 2 + y 1 ^ 2)) •
    !₂[2 * y 0, 2 * y 1, σ * (1 - y 0 ^ 2 - y 1 ^ 2)]

theorem ne_zero_of_abs_level_lt {x : Space} (h : |level x| < 1) : x ≠ 0 := by
  rintro rfl
  simp [level] at h

/-- The points near the pole `σ`. -/
def poleSource (σ : ℝ) : Set Space := {x | |level x| < 1 ∧ 9 / 10 * ‖x‖ < σ * x 2}

/-- Their coordinates. -/
def poleTarget : Set Space :=
  {y | |y 2| < 1 ∧ 9 / 10 * (1 + y 0 ^ 2 + y 1 ^ 2) < 1 - y 0 ^ 2 - y 1 ^ 2}

theorem lt_mul_axial {σ : ℝ} {x : Space} (hx : x ∈ poleSource σ) : 9 / 10 < σ * axial x := by
  have hpos := norm_pos_iff.2 (ne_zero_of_abs_level_lt hx.1)
  rw [axial, dirCoord, ← mul_div_assoc, lt_div_iff₀ hpos]
  exact hx.2

theorem norm_poleCoordInv {σ : ℝ} (hσ : σ ^ 2 = 1) {y : Space} (hy : y ∈ poleTarget) :
    ‖poleCoordInv σ y‖ = Real.sqrt (2 + y 2) := by
  have h1 : (0 : ℝ) < 1 + y 0 ^ 2 + y 1 ^ 2 := by positivity
  have h2 : 0 < 2 + y 2 := by linarith [(abs_lt.1 hy.1).1]
  have h : ‖(!₂[2 * y 0, 2 * y 1, σ * (1 - y 0 ^ 2 - y 1 ^ 2)] : Space)‖ =
      1 + y 0 ^ 2 + y 1 ^ 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) h1.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp
    linear_combination (1 - y 0 ^ 2 - y 1 ^ 2) ^ 2 * hσ
  rw [poleCoordInv, norm_smul, h, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_mul_cancel₀ _ h1.ne']

theorem contDiffAt_poleCoord {σ : ℝ} {x : Space} (hx : x ∈ poleSource σ) :
    ContDiffAt ℝ ∞ (poleCoord σ) x := by
  have h0 := ne_zero_of_abs_level_lt hx.1
  have hd : ContDiffAt ℝ ∞ (fun y => 1 + σ * axial y) x :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_axial h0))
  have hne : 1 + σ * axial x ≠ 0 := by linarith [lt_mul_axial hx]
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact (contDiffAt_dirCoord 0 h0).div hd hne
  · exact (contDiffAt_dirCoord 1 h0).div hd hne
  · exact contDiff_level.contDiffAt

theorem contDiffAt_poleCoordInv (σ : ℝ) {y : Space} (hy : y ∈ poleTarget) :
    ContDiffAt ℝ ∞ (poleCoordInv σ) y := by
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun z : Space => z i) y := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt
  have hf : ContDiffAt ℝ ∞ (fun z : Space => Real.sqrt (2 + z 2) / (1 + z 0 ^ 2 + z 1 ^ 2)) y :=
    ((contDiffAt_const.add (hc 2)).sqrt (by linarith [(abs_lt.1 hy.1).1] : 2 + y 2 ≠ 0)).div
      ((contDiffAt_const.add ((hc 0).pow 2)).add ((hc 1).pow 2))
      (ne_of_gt (by positivity : (0 : ℝ) < 1 + y 0 ^ 2 + y 1 ^ 2))
  have hg : ContDiffAt ℝ ∞
      (fun z : Space => (!₂[2 * z 0, 2 * z 1, σ * (1 - z 0 ^ 2 - z 1 ^ 2)] : Space)) y := by
    refine contDiffAt_piLp' 2 fun i => ?_
    fin_cases i
    · exact contDiffAt_const.mul (hc 0)
    · exact contDiffAt_const.mul (hc 1)
    · exact contDiffAt_const.mul ((contDiffAt_const.sub ((hc 0).pow 2)).sub ((hc 1).pow 2))
  exact hf.smul hg

theorem poleCoord_mem {σ : ℝ} (hσ : σ ^ 2 = 1) {x : Space} (hx : x ∈ poleSource σ) :
    poleCoord σ x ∈ poleTarget := by
  have hd := sum_dirCoord_sq (ne_zero_of_abs_level_lt hx.1)
  have hz := lt_mul_axial hx
  refine ⟨by simpa [poleCoord] using hx.1, ?_⟩
  simp only [poleCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hne : 0 < 1 + σ * axial x := by linarith
  field_simp
  nlinarith

theorem poleCoordInv_poleCoord {σ : ℝ} (hσ : σ ^ 2 = 1) {x : Space} (hx : x ∈ poleSource σ) :
    poleCoordInv σ (poleCoord σ x) = x := by
  have h0 := ne_zero_of_abs_level_lt hx.1
  have hd := sum_dirCoord_sq h0
  have hne : 0 < 1 + σ * axial x := by linarith [lt_mul_axial hx]
  have hn := norm_ne_zero_iff.2 h0
  have hs : Real.sqrt (2 + level x) = ‖x‖ := by
    rw [level, add_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
  have hA : 1 + (dirCoord 0 x / (1 + σ * axial x)) ^ 2 + (dirCoord 1 x / (1 + σ * axial x)) ^ 2 =
      2 / (1 + σ * axial x) := by
    field_simp
    linear_combination hd + axial x ^ 2 * hσ
  have hB : σ * (1 - (dirCoord 0 x / (1 + σ * axial x)) ^ 2 -
      (dirCoord 1 x / (1 + σ * axial x)) ^ 2) = 2 * axial x / (1 + σ * axial x) := by
    field_simp
    linear_combination (-σ) * hd + (2 * axial x + σ * axial x ^ 2) * hσ
  ext i
  simp only [poleCoordInv, poleCoord, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hs, hA, hB]
  have hc : ∀ j, x j = dirCoord j x * ‖x‖ := fun j => by rw [dirCoord, div_mul_cancel₀ _ hn]
  simp only [axial] at hne
  have hne' := hne.ne'
  fin_cases i <;> simp [hc, axial] <;> field_simp

theorem poleCoordInv_mem {σ : ℝ} (hσ : σ ^ 2 = 1) {y : Space} (hy : y ∈ poleTarget) :
    poleCoordInv σ y ∈ poleSource σ ∧ poleCoord σ (poleCoordInv σ y) = y := by
  have hn := norm_poleCoordInv hσ hy
  have hA : (0 : ℝ) < 1 + y 0 ^ 2 + y 1 ^ 2 := by positivity
  have h2 : 0 < 2 + y 2 := by linarith [(abs_lt.1 hy.1).1]
  have hr := Real.sqrt_pos.2 h2
  have hl : level (poleCoordInv σ y) = y 2 := by
    rw [level, hn, Real.sq_sqrt h2.le]; ring
  have hz : σ * axial (poleCoordInv σ y) = (1 - y 0 ^ 2 - y 1 ^ 2) / (1 + y 0 ^ 2 + y 1 ^ 2) := by
    rw [axial, dirCoord, hn]
    simp [poleCoordInv]
    field_simp
    linear_combination (1 - y 0 ^ 2 - y 1 ^ 2) * hσ
  refine ⟨⟨by rw [hl]; exact hy.1, ?_⟩, ?_⟩
  · rw [hn]
    simp [poleCoordInv]
    rw [show σ * (Real.sqrt (2 + y 2) / (1 + y 0 ^ 2 + y 1 ^ 2) * (σ * (1 - y 0 ^ 2 - y 1 ^ 2))) =
      σ ^ 2 * (Real.sqrt (2 + y 2) * (1 - y 0 ^ 2 - y 1 ^ 2)) / (1 + y 0 ^ 2 + y 1 ^ 2) by ring,
      hσ, one_mul, lt_div_iff₀ hA]
    nlinarith [mul_lt_mul_of_pos_left hy.2 hr]
  · have h1 : 1 + σ * axial (poleCoordInv σ y) = 2 / (1 + y 0 ^ 2 + y 1 ^ 2) := by
      rw [hz]; field_simp; ring
    ext i
    fin_cases i
    · simp [poleCoord, h1]
      rw [dirCoord, hn]
      simp [poleCoordInv]
      field_simp
    · simp [poleCoord, h1]
      rw [dirCoord, hn]
      simp [poleCoordInv]
      field_simp
    · simp [poleCoord, hl]

/-- The coordinates near the pole. -/
def polePartialHomeomorph (σ : ℝ) (hσ : σ ^ 2 = 1) : OpenPartialHomeomorph Space Space where
  toFun := poleCoord σ
  invFun := poleCoordInv σ
  source := poleSource σ
  target := poleTarget
  map_source' _ hx := poleCoord_mem hσ hx
  map_target' _ hy := (poleCoordInv_mem hσ hy).1
  left_inv' _ hx := poleCoordInv_poleCoord hσ hx
  right_inv' _ hy := (poleCoordInv_mem hσ hy).2
  open_source := (isOpen_lt contDiff_level.continuous.abs continuous_const).inter
    (isOpen_lt (continuous_const.mul continuous_norm)
      (continuous_const.mul (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous))
  open_target := by
    have hc : ∀ i : Fin 3, Continuous fun y : Space => y i := fun i =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
    exact (isOpen_lt (hc 2).abs continuous_const).inter
      (isOpen_lt (continuous_const.mul ((continuous_const.add ((hc 0).pow 2)).add ((hc 1).pow 2)))
        ((continuous_const.sub ((hc 0).pow 2)).sub ((hc 1).pow 2)))
  continuousOn_toFun _ hx := (contDiffAt_poleCoord hx).continuousAt.continuousWithinAt
  continuousOn_invFun _ hy := (contDiffAt_poleCoordInv σ hy).continuousAt.continuousWithinAt

theorem hasDerivAt_poleCoord {a b σ : ℝ} (hσ : σ ^ 2 = 1) {c : ℝ → Space} {t : ℝ}
    (hc : HasDerivAt c (ambientField a b (c t)) t) (hx : c t ∈ poleSource σ) :
    HasDerivAt (fun r => poleCoord σ (c r))
      !₂[-σ * poleCoord σ (c t) 0, -σ * poleCoord σ (c t) 1, σ * poleCoord σ (c t) 2] t := by
  have h0 := ne_zero_of_abs_level_lt hx.1
  have hz := lt_mul_axial hx
  have hl := hasDerivWithinAt_univ.1 (hasDerivWithinAt_level hc.hasDerivWithinAt h0)
  have hd := fun i => hasDerivWithinAt_univ.1 (hasDerivWithinAt_dirCoord hc.hasDerivWithinAt h0 i)
  have ha := hasDerivWithinAt_univ.1 (hasDerivWithinAt_axial hc.hasDerivWithinAt h0)
  have hne : 1 + σ * axial (c t) ≠ 0 := by linarith
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (f := fun r i => poleCoord σ (c r) i) (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · refine ((hd 0).div ((ha.const_mul σ).const_add 1) hne).congr_deriv ?_
    simp [poleCoord]
    rw [div_eq_iff (pow_ne_zero 2 hne)]
    field_simp
    linear_combination (dirCoord 0 (c t) * axial (c t)) * hσ
  · refine ((hd 1).div ((ha.const_mul σ).const_add 1) hne).congr_deriv ?_
    simp [poleCoord]
    rw [div_eq_iff (pow_ne_zero 2 hne)]
    field_simp
    linear_combination (dirCoord 1 (c t) * axial (c t)) * hσ
  · refine hl.congr_deriv ?_
    have habs : (9 / 10 : ℝ) ≤ |axial (c t)| := by
      rcases sq_eq_one_iff.1 hσ with rfl | rfl
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    simp [poleCoord, levelRate, twistRate_eq_zero (a := a) (b := b) (by linarith : 1 / 2 ≤ |axial (c t)|)]
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · rw [push_of_le (by linarith)]; ring
    · rw [push_of_le_neg (by linarith)]; ring

theorem polePoint_mem_poleSource {σ : ℝ} (hσ : σ ^ 2 = 1) : polePoint σ ∈ poleSource σ := by
  refine ⟨by rw [level_polePoint hσ]; norm_num, ?_⟩
  have hn : ‖polePoint σ‖ = Real.sqrt 2 := by
    rw [← norm_sq_polePoint hσ, Real.sqrt_sq (norm_nonneg _)]
  rw [hn]
  simp [polePoint]
  rw [← mul_assoc, ← sq, hσ, one_mul]
  linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]

theorem poleCoord_polePoint {σ : ℝ} (hσ : σ ^ 2 = 1) : poleCoord σ (polePoint σ) = 0 := by
  ext i
  fin_cases i
  · simp [poleCoord, dirCoord, polePoint]
  · simp [poleCoord, dirCoord, polePoint]
  · simp [poleCoord, level_polePoint hσ]

theorem poleSource_subset_interior {σ : ℝ} {x : Space} (hx : x ∈ poleSource σ) : 0 < gauge x := by
  have h := (sq_lt_one_iff_abs_lt_one _).2 hx.1
  unfold gauge
  linarith

/-- Coordinates `A ∘ poleCoord σ`, with `A` an affine change that puts the pole into the open
half-space, give a zero of index `k` when `A` turns the rates into the signs of that index. -/
theorem hasStandardZero_pole (a b : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (A : Space ≃L[ℝ] Space) (k : ℕ)
    (shift : Space) (hshift : ∀ y ∈ poleTarget, 0 < (A y + shift) 0)
    (hA : ∀ y : Space, A !₂[-σ * y 0, -σ * y 1, σ * y 2] =
      WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * A y i) :
    HasStandardZero (field a b) (mk (polePoint σ) (polePoint_mem hσ)) k := by
  let T : Space ≃ₜ Space := A.toHomeomorph.trans (Homeomorph.addRight shift)
  let e : OpenPartialHomeomorph Space Space :=
    (polePartialHomeomorph σ hσ).trans T.toOpenPartialHomeomorph
  have hes : e.source = poleSource σ := by simp [e, polePartialHomeomorph]
  have hev : ∀ x, e x = A (poleCoord σ x) + shift := fun x => rfl
  let c : SubdomainChart 3 carrier :=
    { toFlat := e
      contMDiffOn := contMDiffOn_iff_contDiffOn.2 fun x hx => by
        have hx' : x ∈ poleSource σ := hes ▸ hx
        exact (((A.contDiff.contDiffAt).comp x (contDiffAt_poleCoord hx')).add
          contDiffAt_const).contDiffWithinAt
      contMDiffOn_symm := contMDiffOn_iff_contDiffOn.2 fun y hy => by
        have hy' : A.symm (y + -shift) ∈ poleTarget := hy.2
        exact ((contDiffAt_poleCoordInv σ hy').comp y
          (A.symm.contDiff.contDiffAt.comp y (contDiffAt_id.add contDiffAt_const))).contDiffWithinAt
      mem_iff := fun x hx => by
        have hx' : x ∈ poleSource σ := hes ▸ hx
        refine iff_of_true (poleSource_subset_interior hx').le ?_
        rw [hev]
        exact (hshift _ (poleCoord_mem hσ hx')).le }
  set p : Shell := mk (polePoint σ) (polePoint_mem hσ)
  have hp : p.val ∈ poleSource σ := polePoint_mem_poleSource hσ
  let E : OpenPartialHomeomorph Shell (EuclideanHalfSpace 3) := c.chart p
  have hE : ∀ r : Shell, r.val ∈ e.source → (E r).1 = A (poleCoord σ r.val) + shift :=
    fun r hr => c.chart_apply p hr
  refine ⟨(mem_interior_iff p).2 (abs_lt.1 hp.1), E,
    IsManifold.subset_maximalAtlas ⟨c, p, rfl⟩, (hes.symm ▸ hp : p.val ∈ e.source),
    fun q hq => ?_⟩
  have hqs : q.val ∈ poleSource σ := hes ▸ (hq : q.val ∈ e.source)
  rw [hE q hq, hE p (hes.symm ▸ hp)]
  have hG : ContDiffAt ℝ ∞ (fun x => A (poleCoord σ x) + shift) q.val :=
    ((A.contDiff.contDiffAt).comp q.val (contDiffAt_poleCoord hqs)).add contDiffAt_const
  have hloc : (fun r : Shell => (E r).1) =ᶠ[𝓝 q]
      (fun x => A (poleCoord σ x) + shift) ∘ val := by
    filter_upwards [continuous_val.continuousAt.eventually
      (e.open_source.mem_nhds (hq : q.val ∈ e.source))] with r hr
    exact hE r hr
  have hd : mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) (fun r : Shell => (E r).1) q =
      (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (fun x => A (poleCoord σ x) + shift) q.val).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) val q) :=
    hloc.mfderiv_eq.trans (mfderiv_comp q (hG.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_val q).mdifferentiableAt (by simp)))
  refine (congrArg (fun L : TangentSpace (𝓡∂ 3) q →L[ℝ] Space => L (field a b q)) hd).trans ?_
  show mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (fun x => A (poleCoord σ x) + shift) q.val
    (mvfderiv (𝓡∂ 3) val q (field a b q)) = _
  rw [mfderiv_eq_fderiv, mvfderiv_field]
  have hc : HasDerivAt (fun t : ℝ => q.val + t • ambientField a b q.val)
      (ambientField a b q.val) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ambientField a b q.val)).const_add q.val
  have h1 := hasDerivAt_poleCoord (a := a) (b := b) hσ
    (c := fun t : ℝ => q.val + t • ambientField a b q.val) (t := 0) (by simpa using hc)
    (by simpa using hqs)
  have h2 := (A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).add_const shift
  have h3 := ((hG.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hc
    (by simp)
  refine (h3.unique h2).trans ?_
  simp only [zero_smul, add_zero]
  ext i
  have h := congrArg (fun v : Space => v i) (hA (poleCoord σ q.val))
  simp [p, poleCoord_polePoint hσ] at h ⊢
  exact h

theorem axial_polePoint {σ : ℝ} (hσ : σ ^ 2 = 1) : axial (polePoint σ) = σ := by
  have hn : ‖polePoint σ‖ = Real.sqrt 2 := by
    rw [← norm_sq_polePoint hσ, Real.sqrt_sq (norm_nonneg _)]
  rw [axial, dirCoord, hn]
  simp [polePoint]

/-- The south pole is a zero of index one at negative height. -/
theorem isLowerSaddle_southPole (a b : ℝ) : IsLowerSaddle (field a b) height southPole := by
  refine ⟨?_, height_neg (by rw [southPole, val_mk, axial_polePoint (by norm_num)]; norm_num)⟩
  let P : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  refine hasStandardZero_pole a b (by norm_num)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ P).toContinuousLinearEquiv 1 !₂[2, 0, 0]
    (fun y hy => ?_) fun y => ?_
  · simp [P, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    linarith [(abs_lt.1 hy.1).1]
  · ext i
    fin_cases i <;>
      simp [P, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]

/-- The north pole is a zero of index two at positive height. -/
theorem isUpperSaddle_northPole (a b : ℝ) : IsUpperSaddle (field a b) height northPole := by
  refine ⟨?_, height_pos (by rw [northPole, val_mk, axial_polePoint (by norm_num)]; norm_num)⟩
  refine hasStandardZero_pole a b (by norm_num) (ContinuousLinearEquiv.refl ℝ Space) 2 !₂[2, 0, 0]
    (fun y hy => ?_) fun y => ?_
  · simp
    nlinarith [hy.2, sq_nonneg (y 1)]
  · ext i
    fin_cases i <;> simp

end Sutured.Shell
