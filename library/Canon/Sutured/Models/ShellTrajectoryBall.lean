/-
A chart ball about the trajectory through a crossing of the shell diagrams.
-/
import Canon.Sutured.GeneratorSpinc
import Canon.Sutured.Models.ShellField

/-!
# Balls about the meridians of the middle sphere

For `σ = ± 1` the half meridian `x₀ = 0, σ x₁ ≥ 0` of the middle sphere joins the two zeros of the
fields of the shell.  A chart made of the level and the stereographic projection of the direction
gives a closed ball in the interior of the shell about it, and a weight supported in the ball is
one on the half meridian.

## Main definitions and results

* `Sutured.Shell.meridianBall`, `Sutured.Shell.isInteriorBall_meridianBall`.
* `Sutured.Shell.weight`, `Sutured.Shell.mem_meridianBall_of_weight_pos`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.Shell

/-- The weight near the half meridian on the side `σ`. -/
def weight (σ : ℝ) (x : Space) : ℝ :=
  Real.smoothTransition (2 - 8 * (level x ^ 2 + dirCoord 0 x ^ 2)) *
    Real.smoothTransition (1 + 4 * (σ * dirCoord 1 x))

/-- The weight is not negative. -/
theorem weight_nonneg (σ : ℝ) (x : Space) : 0 ≤ weight σ x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- On the half meridian the weight is one. -/
theorem weight_eq_one {σ : ℝ} {x : Space} (hs : level x = 0) (h0 : dirCoord 0 x = 0)
    (h1 : 0 ≤ σ * dirCoord 1 x) : weight σ x = 1 := by
  rw [weight, hs, h0, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The weight is smooth off the origin. -/
theorem contDiffAt_weight (σ : ℝ) {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (weight σ) x :=
  (Real.smoothTransition.contDiff.contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_const.mul
      ((contDiff_level.contDiffAt.pow 2).add ((contDiffAt_dirCoord 0 hx).pow 2))))).mul
    (Real.smoothTransition.contDiff.contDiffAt.comp x (contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_const.mul (contDiffAt_dirCoord 1 hx)))))

/-- Where the weight is not zero the level and the first direction coordinate are small and the
second is not far below zero. -/
theorem of_weight_pos {σ : ℝ} {x : Space} (h : 0 < weight σ x) :
    level x ^ 2 + dirCoord 0 x ^ 2 < 1 / 4 ∧ -(1 / 4) < σ * dirCoord 1 x := by
  constructor
  · by_contra h'
    rw [weight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul] at h
    exact h.false
  · by_contra h'
    rw [weight, Real.smoothTransition.zero_of_nonpos (x := 1 + _) (by linarith), mul_zero] at h
    exact h.false

/-- A number moved into `[-1, 1]`. -/
def clampUnit (s : ℝ) : ℝ := max (-1) (min 1 s)

/-- The direction whose projection from `(0, -σ, 0)` is `(X, Z)`. -/
def stereoDir (σ X Z : ℝ) : Space :=
  (1 + (X ^ 2 + Z ^ 2))⁻¹ • !₂[2 * X, σ * (1 - (X ^ 2 + Z ^ 2)), 2 * Z]

/-- The stereographic directions are unit vectors. -/
theorem norm_stereoDir {σ : ℝ} (hσ : σ ^ 2 = 1) (X Z : ℝ) : ‖stereoDir σ X Z‖ = 1 := by
  have hq : 0 < 1 + (X ^ 2 + Z ^ 2) := by positivity
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [stereoDir, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs, mul_pow, hσ]
  field_simp
  ring

/-- The point with given chart coordinates. -/
def meridianPoint (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : Space :=
  Real.sqrt (2 + clampUnit ((w 0 - 10) / 2)) • stereoDir σ (w 1) (w 2)

/-- The clamp lands in `[-1, 1]`. -/
theorem clampUnit_mem (s : ℝ) : clampUnit s ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The level of a point with given chart coordinates. -/
theorem level_meridianPoint {σ : ℝ} (hσ : σ ^ 2 = 1) (w : EuclideanSpace ℝ (Fin 3)) :
    level (meridianPoint σ w) = clampUnit ((w 0 - 10) / 2) := by
  have h := clampUnit_mem ((w 0 - 10) / 2)
  rw [level, meridianPoint, norm_smul, norm_stereoDir hσ, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith [h.1])]
  ring

/-- The direction of a point with given chart coordinates. -/
theorem dirCoord_meridianPoint {σ : ℝ} (hσ : σ ^ 2 = 1) (w : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : dirCoord i (meridianPoint σ w) = stereoDir σ (w 1) (w 2) i := by
  have h := clampUnit_mem ((w 0 - 10) / 2)
  have hs : 0 < Real.sqrt (2 + clampUnit ((w 0 - 10) / 2)) := Real.sqrt_pos.2 (by linarith [h.1])
  rw [dirCoord, meridianPoint, norm_smul, norm_stereoDir hσ, mul_one,
    Real.norm_of_nonneg hs.le, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hs.ne']

/-- A point with given chart coordinates is in the shell. -/
theorem meridianPoint_mem {σ : ℝ} (hσ : σ ^ 2 = 1) (w : EuclideanSpace ℝ (Fin 3)) :
    meridianPoint σ w ∈ carrier := by
  have h := clampUnit_mem ((w 0 - 10) / 2)
  show 0 ≤ gauge _
  rw [gauge, level_meridianPoint hσ]
  nlinarith [h.1, h.2]

/-- The chart coordinates of a point of space. -/
def meridianCoord (σ : ℝ) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  !₂[10 + 2 * level x, dirCoord 0 x / (1 + σ * dirCoord 1 x),
    dirCoord 2 x / (1 + σ * dirCoord 1 x)]

/-- The first coordinate is positive on the shell. -/
theorem meridianCoord_zero_nonneg (σ : ℝ) (p : Shell) : 0 ≤ meridianCoord σ p.val 0 := by
  have := (abs_le.1 (abs_level_val_le p)).1
  simp [meridianCoord]
  linarith

/-- The chart about the half meridian on the side `σ`. -/
def meridianChart (σ : ℝ) (hσ : σ ^ 2 = 1) :
    OpenPartialHomeomorph Shell (EuclideanHalfSpace 3) where
  toFun p := ⟨meridianCoord σ p.val, meridianCoord_zero_nonneg σ p⟩
  invFun w := mk (meridianPoint σ w.1) (meridianPoint_mem hσ w.1)
  source := {p | level p.val ∈ Ioo (-1 : ℝ) 1 ∧ -1 < σ * dirCoord 1 p.val}
  target := {w | w.1 0 ∈ Ioo (8 : ℝ) 12}
  map_source' p hp := by
    show meridianCoord σ p.val 0 ∈ Ioo (8 : ℝ) 12
    simp [meridianCoord]
    constructor <;> linarith [hp.1.1, hp.1.2]
  map_target' w hw := by
    refine ⟨?_, ?_⟩
    · rw [val_mk, level_meridianPoint hσ, clampUnit, min_eq_right (by linarith [hw.2]),
        max_eq_right (by linarith [hw.1])]
      constructor <;> linarith [hw.1, hw.2]
    · rw [val_mk, dirCoord_meridianPoint hσ]
      simp only [stereoDir, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hq : 0 < 1 + (w.1 1 ^ 2 + w.1 2 ^ 2) := by positivity
      rw [show σ * ((1 + (w.1 1 ^ 2 + w.1 2 ^ 2))⁻¹ * (σ * (1 - (w.1 1 ^ 2 + w.1 2 ^ 2)))) =
        (σ ^ 2 * (1 - (w.1 1 ^ 2 + w.1 2 ^ 2))) / (1 + (w.1 1 ^ 2 + w.1 2 ^ 2)) by ring, hσ, one_mul,
        lt_div_iff₀ hq]
      linarith
  left_inv' p hp := by
    refine Shell.ext ?_
    have hd : 0 < 1 + σ * dirCoord 1 p.val := by linarith [hp.2]
    have hx : p.val ≠ 0 := norm_ne_zero_iff.1 (norm_val_pos p).ne'
    have hsum := sum_dirCoord_sq hx
    rw [axial] at hsum
    set A := dirCoord 0 p.val
    set B := dirCoord 1 p.val
    set C := dirCoord 2 p.val
    have hq : 1 + ((A / (1 + σ * B)) ^ 2 + (C / (1 + σ * B)) ^ 2) = 2 / (1 + σ * B) := by
      field_simp
      linear_combination hsum + B ^ 2 * hσ
    have hn : Real.sqrt (2 + level p.val) = ‖p.val‖ := by
      rw [level, add_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
    rw [val_mk]
    simp only [meridianPoint, meridianCoord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [show (10 + 2 * level p.val - 10) / 2 = level p.val by ring, clampUnit,
      min_eq_right hp.1.2.le, max_eq_right hp.1.1.le, hn]
    ext i
    have hcoord : ∀ j, dirCoord j p.val * ‖p.val‖ = p.val j := fun j =>
      div_mul_cancel₀ _ (norm_val_pos p).ne'
    rw [← hcoord i, PiLp.smul_apply, stereoDir, PiLp.smul_apply, hq]
    simp only [smul_eq_mul]
    fin_cases i
    · show _ = A * _
      simp [A, B]
      field_simp
      exact mul_div_cancel_left₀ _ hd.ne'
    · show _ = B * _
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show 1 - ((A / (1 + σ * B)) ^ 2 + (C / (1 + σ * B)) ^ 2) = 2 - 2 / (1 + σ * B) by
        rw [← hq]; ring]
      field_simp
      linear_combination B * hσ
    · show _ = C * _
      simp [B, C]
      field_simp
      exact mul_div_cancel_left₀ _ hd.ne'
  right_inv' w hw := by
    refine Subtype.ext ?_
    have hq : 0 < 1 + (w.1 1 ^ 2 + w.1 2 ^ 2) := by positivity
    have hden : 1 + σ * stereoDir σ (w.1 1) (w.1 2) 1 = 2 / (1 + (w.1 1 ^ 2 + w.1 2 ^ 2)) := by
      simp [stereoDir]
      field_simp
      linear_combination (1 - (w.1 1 ^ 2 + w.1 2 ^ 2)) * hσ
    show meridianCoord σ (meridianPoint σ w.1) = w.1
    rw [meridianCoord, level_meridianPoint hσ, dirCoord_meridianPoint hσ,
      dirCoord_meridianPoint hσ, dirCoord_meridianPoint hσ, hden, clampUnit,
      min_eq_right (by linarith [hw.2]), max_eq_right (by linarith [hw.1])]
    ext i
    fin_cases i <;> simp [stereoDir] <;> field_simp <;> ring
  open_source := by
    have hd : Continuous fun p : Shell => dirCoord 1 p.val :=
      continuous_iff_continuousAt.2 fun p =>
        (contDiffAt_dirCoord 1 (norm_ne_zero_iff.1 (norm_val_pos p).ne')).continuousAt.comp
          continuous_val.continuousAt
    exact (isOpen_Ioo.preimage (contDiff_level.continuous.comp continuous_val)).inter
      (isOpen_lt continuous_const (continuous_const.mul hd))
  open_target := isOpen_Ioo.preimage
    ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
  continuousOn_toFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    intro p hp
    have hx : p.val ≠ 0 := norm_ne_zero_iff.1 (norm_val_pos p).ne'
    have hd : (1 + σ * dirCoord 1 p.val) ≠ 0 := by linarith [hp.2]
    refine (ContinuousAt.comp (g := meridianCoord σ) ?_
      continuous_val.continuousAt).continuousWithinAt
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    · exact continuousAt_const.add (continuousAt_const.mul
        contDiff_level.continuous.continuousAt)
    · exact (contDiffAt_dirCoord 0 hx).continuousAt.div (continuousAt_const.add
        (continuousAt_const.mul (contDiffAt_dirCoord 1 hx).continuousAt)) hd
    · exact (contDiffAt_dirCoord 2 hx).continuousAt.div (continuousAt_const.add
        (continuousAt_const.mul (contDiffAt_dirCoord 1 hx).continuousAt)) hd
  continuousOn_invFun := by
    refine (Continuous.subtype_mk ?_ _).continuousOn
    have hc : ∀ i : Fin 3, Continuous fun w : EuclideanHalfSpace 3 => w.1 i := fun i =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp continuous_subtype_val
    refine Continuous.smul (f := fun w : EuclideanHalfSpace 3 =>
        Real.sqrt (2 + clampUnit ((w.1 0 - 10) / 2)))
      (g := fun w : EuclideanHalfSpace 3 => stereoDir σ (w.1 1) (w.1 2)) ?_ ?_
    · exact (continuous_const.add (continuous_const.max (continuous_const.min
        (((hc 0).sub continuous_const).div_const 2)))).sqrt
    · show Continuous fun w : EuclideanHalfSpace 3 => (1 + (w.1 1 ^ 2 + w.1 2 ^ 2))⁻¹ •
        (!₂[2 * w.1 1, σ * (1 - (w.1 1 ^ 2 + w.1 2 ^ 2)), 2 * w.1 2] : Space)
      have h1 : Continuous fun w : EuclideanHalfSpace 3 =>
          (![2 * w.1 1, σ * (1 - (w.1 1 ^ 2 + w.1 2 ^ 2)), 2 * w.1 2] : Fin 3 → ℝ) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        exacts [continuous_const.mul (hc 1),
          continuous_const.mul (continuous_const.sub (((hc 1).pow 2).add ((hc 2).pow 2))),
          continuous_const.mul (hc 2)]
      exact ((continuous_const.add (((hc 1).pow 2).add ((hc 2).pow 2))).inv₀ fun w =>
          (by positivity : (0 : ℝ) < 1 + (w.1 1 ^ 2 + w.1 2 ^ 2)).ne').smul
        ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h1)

/-- The chart about a half meridian is in the maximal atlas. -/
theorem meridianChart_mem_maximalAtlas {σ : ℝ} (hσ : σ ^ 2 = 1) :
    meridianChart σ hσ ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ Shell := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · have h : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, Space) ∞ (fun p => meridianCoord σ p.val)
        (meridianChart σ hσ).source := by
      intro p hp
      have hx : p.val ≠ 0 := norm_ne_zero_iff.1 (norm_val_pos p).ne'
      have hd : (1 + σ * dirCoord 1 p.val) ≠ 0 := by linarith [hp.2]
      refine (ContMDiffAt.comp (g := meridianCoord σ) p ?_ (contMDiff_val p)).contMDiffWithinAt
      refine ContDiffAt.contMDiffAt (contDiffAt_euclidean.2 fun i => ?_)
      fin_cases i
      · exact
          contDiffAt_const.add (contDiffAt_const.mul contDiff_level.contDiffAt)
      · exact (contDiffAt_dirCoord 0 hx).div
          (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_dirCoord 1 hx))) hd
      · exact (contDiffAt_dirCoord 2 hx).div
          (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_dirCoord 1 hx))) hd
    refine (((𝓡∂ 3).contMDiffOn_symm).comp h fun p _ => ?_).congr fun p _ =>
      ((𝓡∂ 3).left_inv _).symm
    exact ⟨⟨meridianCoord σ p.val, meridianCoord_zero_nonneg σ p⟩, rfl⟩
  · intro w hw
    refine SubdomainChart.contMDiffWithinAt_of_comp_val exists_chart ?_
    have heq : (fun z : EuclideanHalfSpace 3 => ((meridianChart σ hσ).symm z).val) =ᶠ[
        𝓝[(meridianChart σ hσ).target] w]
        fun z => Real.sqrt (2 + (z.1 0 - 10) / 2) • stereoDir σ (z.1 1) (z.1 2) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      show meridianPoint σ z.1 = _
      rw [meridianPoint, clampUnit, min_eq_right (by linarith [hz.2]),
        max_eq_right (by linarith [hz.1])]
    refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ heq
      (heq.self_of_nhdsWithin hw)
    refine (ContMDiffAt.comp
      (g := fun z : Space => Real.sqrt (2 + (z 0 - 10) / 2) • stereoDir σ (z 1) (z 2)) w ?_
      ((𝓡∂ 3).contMDiff w)).contMDiffWithinAt
    refine ContDiffAt.contMDiffAt ?_
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : Space => z i := fun i =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
    refine ContDiffAt.smul ((contDiffAt_const.add
      (((hc 0).contDiffAt.sub contDiffAt_const).div_const 2)).sqrt ?_) ?_
    · show 2 + (w.1 0 - 10) / 2 ≠ 0
      linarith [hw.1]
    refine ContDiffAt.smul ((contDiffAt_const.add (((hc 1).contDiffAt.pow 2).add
      ((hc 2).contDiffAt.pow 2))).inv ?_) (contDiffAt_euclidean.2 fun i => ?_)
    · exact (by positivity : (0 : ℝ) < 1 + (w.1 1 ^ 2 + w.1 2 ^ 2)).ne'
    · fin_cases i
      exacts [(contDiff_const.mul (hc 1)).contDiffAt, (contDiff_const.mul (contDiff_const.sub
        (((hc 1).pow 2).add ((hc 2).pow 2)))).contDiffAt, (contDiff_const.mul (hc 2)).contDiffAt]

/-- The centre of the chart ball. -/
def meridianCentre : EuclideanHalfSpace 3 := ⟨!₂[10, 0, 0], by simp⟩

/-- The closed ball about the half meridian on the side `σ`. -/
def meridianBall (σ : ℝ) (hσ : σ ^ 2 = 1) : Set Shell :=
  (meridianChart σ hσ).symm '' {z | dist z.1 meridianCentre.1 ≤ 7 / 4}

/-- It is a closed chart ball in the interior. -/
theorem isInteriorBall_meridianBall {σ : ℝ} (hσ : σ ^ 2 = 1) :
    BalancedDiagram.IsInteriorBall (meridianBall σ hσ) := by
  refine ⟨_, meridianChart_mem_maximalAtlas hσ, meridianCentre, 7 / 4, by norm_num,
    by simp [meridianCentre]; norm_num, fun z hz => ?_, rfl⟩
  have h : |z.1 0 - 10| ≤ dist z.1 meridianCentre.1 := by
    have := PiLp.norm_apply_le (z.1 - meridianCentre.1) (0 : Fin 3)
    simpa [dist_eq_norm, meridianCentre] using this
  have := abs_le.1 (h.trans (show dist z.1 meridianCentre.1 ≤ 7 / 4 from hz))
  show z.1 0 ∈ Ioo (8 : ℝ) 12
  constructor <;> linarith [this.1, this.2]

/-- The ball contains the points where the weight is not zero. -/
theorem mem_meridianBall_of_weight_pos {σ : ℝ} (hσ : σ ^ 2 = 1) {p : Shell}
    (h : 0 < weight σ p.val) : p ∈ meridianBall σ hσ := by
  obtain ⟨h1, h2⟩ := of_weight_pos h
  have hs : level p.val ^ 2 < 1 := by nlinarith [sq_nonneg (dirCoord 0 p.val)]
  have hsrc : p ∈ (meridianChart σ hσ).source :=
    ⟨abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hs), by linarith⟩
  refine ⟨meridianChart σ hσ p, ?_, (meridianChart σ hσ).left_inv hsrc⟩
  show dist (meridianCoord σ p.val) meridianCentre.1 ≤ 7 / 4
  rw [dist_eq_norm, ← abs_of_nonneg (show (0 : ℝ) ≤ 7 / 4 by norm_num), ← Real.norm_eq_abs,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [meridianCoord, meridianCentre]
  have hsum := sum_dirCoord_sq (norm_ne_zero_iff.1 (norm_val_pos p).ne')
  rw [axial] at hsum
  set B := dirCoord 1 p.val
  have hd : 0 < 1 + σ * B := by linarith
  have hq : (dirCoord 0 p.val / (1 + σ * B)) ^ 2 + (dirCoord 2 p.val / (1 + σ * B)) ^ 2 =
      (1 - σ * B) / (1 + σ * B) := by
    field_simp
    linear_combination hsum + B ^ 2 * hσ
  have hq' : (1 - σ * B) / (1 + σ * B) ≤ 5 / 3 := by
    rw [div_le_iff₀ hd]
    linarith
  simp only [div_pow, sq_abs, mul_pow] at hq ⊢
  nlinarith [sq_nonneg (dirCoord 0 p.val)]

/-- The closure of a set on the half meridian is in the interior of the ball. -/
theorem closure_subset_interior_meridianBall {σ : ℝ} (hσ : σ ^ 2 = 1) {S : Set Shell}
    (hS : ∀ p ∈ S, level p.val = 0 ∧ dirCoord 0 p.val = 0 ∧ 0 ≤ σ * dirCoord 1 p.val) :
    closure S ⊆ interior (meridianBall σ hσ) := by
  have hd : ∀ i, Continuous fun p : Shell => dirCoord i p.val := fun i =>
    continuous_iff_continuousAt.2 fun p =>
      (contDiffAt_dirCoord i (norm_ne_zero_iff.1 (norm_val_pos p).ne')).continuousAt.comp
        continuous_val.continuousAt
  have hw : Continuous fun p : Shell => weight σ p.val :=
    continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (g := weight σ) (f := val)
        (contDiffAt_weight σ (norm_ne_zero_iff.1 (norm_val_pos p).ne')).continuousAt
        continuous_val.continuousAt
  set K : Set Shell :=
    {p | level p.val = 0 ∧ dirCoord 0 p.val = 0 ∧ 0 ≤ σ * dirCoord 1 p.val}
  set U : Set Shell := {q | 0 < weight σ q.val}
  have hK : IsClosed K :=
    (isClosed_eq (contDiff_level.continuous.comp continuous_val) continuous_const).inter
      ((isClosed_eq (hd 0) continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (hd 1))))
  have hU : IsOpen U := isOpen_lt continuous_const hw
  have hUB : U ⊆ meridianBall σ hσ := fun q hq => mem_meridianBall_of_weight_pos hσ hq
  have hKU : K ⊆ U := fun p hp => by
    show 0 < weight σ p.val
    rw [weight_eq_one hp.1 hp.2.1 hp.2.2]
    exact one_pos
  exact (closure_minimal hS hK).trans (hKU.trans (interior_maximal hUB hU))

end Sutured.Shell
