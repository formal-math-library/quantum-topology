/-
An open book whose page is a torus with a hole.
-/
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Links3.Surface.TorusHole
import Canon.Lemmas.Manifold.SubmersiveLevelSetMaps
import Canon.Lemmas.Manifold.SubmersiveLevelSetOrientation

/-!
# The open book of the torus with a hole

The points `(a, b, w)` of `ℂ³` with `|a| = |b| = 1` and `|a - 1|² + |b - 1|² = 1/4 + |w|²` form a
closed 3-manifold.  The points with `w = 0` form a knot, and off it the angle of `w` is a map to the
circle whose fibres are tori with a hole.  The rotations of `w` turn it.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Supplements.TorusBook

attribute [local instance] finrank_real_complex_fact'

/-! ### The closed manifold -/

/-- The equations of the open book. -/
def equations (p : ℂ × ℂ × ℂ) : ℝ × ℝ × ℝ :=
  (‖p.1‖ ^ 2 - 1, ‖p.2.1‖ ^ 2 - 1, ‖p.1 - 1‖ ^ 2 + ‖p.2.1 - 1‖ ^ 2 - 1 / 4 - ‖p.2.2‖ ^ 2)

/-- The open book, as a set. -/
def carrier : Set (ℂ × ℂ × ℂ) := {p | equations p = 0}

/-- The points of the open book. -/
theorem mem_carrier_iff {p : ℂ × ℂ × ℂ} : p ∈ carrier ↔ ‖p.1‖ ^ 2 = 1 ∧ ‖p.2.1‖ ^ 2 = 1 ∧
    ‖p.1 - 1‖ ^ 2 + ‖p.2.1 - 1‖ ^ 2 = 1 / 4 + ‖p.2.2‖ ^ 2 := by
  show (_, _, _) = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, sub_eq_zero, sub_eq_zero, sub_sub, sub_eq_zero]

/-- The equations are smooth. -/
theorem contDiff_equations : ContDiff ℝ ∞ equations := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ × ℂ => p.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ × ℂ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ × ℂ => p.2.2 := contDiff_snd.comp contDiff_snd
  exact ((h1.norm_sq ℝ).sub contDiff_const).prodMk (((h2.norm_sq ℝ).sub contDiff_const).prodMk
    (((((h1.sub contDiff_const).norm_sq ℝ).add ((h2.sub contDiff_const).norm_sq ℝ)).sub
      contDiff_const).sub (h3.norm_sq ℝ)))

/-- The derivative of the equations. -/
theorem fderiv_equations (p v : ℂ × ℂ × ℂ) : fderiv ℝ equations p v =
    (2 * inner ℝ p.1 v.1, 2 * inner ℝ p.2.1 v.2.1,
      2 * inner ℝ (p.1 - 1) v.1 + 2 * inner ℝ (p.2.1 - 1) v.2.1 - 2 * inner ℝ p.2.2 v.2.2) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ × ℂ => p.1) (.fst ℝ _ _) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × ℂ × ℂ => p.2.1) ((.fst ℝ _ _ : ℂ × ℂ →L[ℝ] ℂ).comp
    (.snd ℝ _ _)) p := hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℂ × ℂ × ℂ => p.2.2) ((.snd ℝ _ _ : ℂ × ℂ →L[ℝ] ℂ).comp
    (.snd ℝ _ _)) p := hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h : HasFDerivAt equations _ p := (h1.norm_sq.sub_const 1).prodMk
    ((h2.norm_sq.sub_const 1).prodMk (((((h1.sub_const 1).norm_sq).add
      ((h2.sub_const 1).norm_sq)).sub_const (1 / 4)).sub h3.norm_sq))
  rw [h.fderiv]
  simp only [ContinuousLinearMap.prod_apply, sub_apply,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']

/-- **The open book is regular.** -/
theorem isSubmersiveLevelSet : Manifold.IsSubmersiveLevelSet carrier equations where
  mem_iff _ := Iff.rfl
  contDiff := contDiff_equations
  surjective_fderiv := by
    rintro ⟨a, b, w⟩ hp ⟨x, y, z⟩
    obtain ⟨ha, hb, hw⟩ := mem_carrier_iff.1 hp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im] at ha hb hw
    set N : ℝ := a.im ^ 2 + b.im ^ 2 + (w.re ^ 2 + w.im ^ 2) with hN
    have hN0 : N ≠ 0 := fun h0 => by
      have s1 := sq_nonneg a.im
      have s2 := sq_nonneg b.im
      have s3 := sq_nonneg w.re
      have s4 := sq_nonneg w.im
      have h1 : a.im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have h2 : b.im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have h3 : w.re = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have h4 : w.im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      rw [h1] at ha hw
      rw [h2] at hb hw
      rw [h3, h4] at hw
      have h5 : (a.re - 1) * (a.re + 1) = 0 := by linarith
      have h6 : (b.re - 1) * (b.re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h5 | h5 <;> rcases mul_eq_zero.1 h6 with h6 | h6 <;> nlinarith
    set k : ℝ := (z - x - y + x * a.re + y * b.re) / (2 * N) with hk
    have hk' : 2 * N * k = z - x - y + x * a.re + y * b.re := by
      rw [hk]; field_simp
    refine ⟨(⟨x / 2, k * a.im⟩ * a, ⟨y / 2, k * b.im⟩ * b, -(k : ℂ) * w), ?_⟩
    rw [fderiv_equations]
    simp only [Complex.inner, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · simp
      linear_combination x * ha
    · simp
      linear_combination y * hb
    · simp
      rw [← sub_eq_zero]
      linear_combination x * ha + y * hb + hk'

/-- The dimensions agree. -/
theorem finrank_eq : finrank ℝ (ℂ × ℂ × ℂ) = 3 + finrank ℝ (ℝ × ℝ × ℝ) := by
  simp [Complex.finrank_real_complex]

/-- The charts of the open book. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) carrier :=
  isSubmersiveLevelSet.chartedSpace finrank_eq

/-- The open book is smooth. -/
instance : IsManifold (𝓡 3) ∞ carrier := isSubmersiveLevelSet.isManifold finrank_eq

/-- The open book is compact. -/
instance : CompactSpace carrier := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded
    (isClosed_singleton.preimage contDiff_equations.continuous) ?_)
  refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ × ℂ)) (r := 3)).subset fun p hp => ?_
  obtain ⟨ha, hb, hw⟩ := mem_carrier_iff.1 hp
  have h1 : ‖p.1‖ = 1 := by nlinarith [norm_nonneg p.1]
  have h2 : ‖p.2.1‖ = 1 := by nlinarith [norm_nonneg p.2.1]
  have h3 : ‖p.1 - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [h1, norm_one]; norm_num)
  have h4 : ‖p.2.1 - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [h2, norm_one]; norm_num)
  have h5 : ‖p.2.2‖ ≤ 3 := by
    nlinarith [norm_nonneg p.2.2, norm_nonneg (p.1 - 1), norm_nonneg (p.2.1 - 1)]
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, h1, h2]
  exact max_le (by norm_num) (max_le (by norm_num) h5)

/-- The open book in the space of its coordinates. -/
theorem contMDiff_val : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ (Subtype.val : carrier → ℂ × ℂ × ℂ) :=
  isSubmersiveLevelSet.contMDiff_val finrank_eq

/-! ### The knot and its tube -/

/-- The point of the circle whose half angle has sine `x`. -/
def turn (x : ℝ) : ℂ := ((1 - 2 * x ^ 2 : ℝ) : ℂ) + ((2 * x * √(1 - x ^ 2) : ℝ) : ℂ) * Complex.I

/-- The sine of the half angle of a point of the circle, whose angle lies in `(-π, π]`. -/
def halfSine (a : ℂ) : ℝ := Real.sin (a.arg / 2)

/-- The coordinates of a point of the circle. -/
theorem turn_re_im (x : ℝ) : (turn x).re = 1 - 2 * x ^ 2 ∧ (turn x).im = 2 * x * √(1 - x ^ 2) := by
  simp [turn, -Complex.ofReal_pow]

/-- The point lies on the circle, at distance `2 |x|` from `1`. -/
theorem norm_turn {x : ℝ} (hx : x ^ 2 < 1) : ‖turn x‖ ^ 2 = 1 ∧ ‖turn x - 1‖ ^ 2 = 4 * x ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by linarith)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, turn_re_im]
  constructor
  · linear_combination 4 * x ^ 2 * h
  · linear_combination 4 * x ^ 2 * h

/-- The sine of the half angle is found back. -/
theorem halfSine_turn {x : ℝ} (hx : x ^ 2 < 1) : halfSine (turn x) = x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 hx)
  have h : turn x = Complex.cos (2 * Real.arcsin x : ℝ) +
      Complex.sin (2 * Real.arcsin x : ℝ) * Complex.I := by
    rw [turn, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul, Real.sin_two_mul,
      Real.sin_arcsin h1.le h2.le, Real.cos_arcsin, Real.sq_sqrt (by linarith)]
    ring_nf
  have h3 := Real.neg_pi_div_two_lt_arcsin.2 h1
  have h4 := Real.arcsin_le_pi_div_two x
  rw [halfSine, h, Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩,
    mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin h1.le h2.le]

/-- The distance of the curve over `w` from the middle of the hole. -/
def radius (w : ℂ) : ℝ := √(1 / 16 + ‖w‖ ^ 2 / 4)

/-- The distances are positive. -/
theorem radius_pos (w : ℂ) : 0 < radius w := Real.sqrt_pos.2 (by positivity)

/-- The squares of the distances. -/
theorem radius_sq (w : ℂ) : radius w ^ 2 = 1 / 16 + ‖w‖ ^ 2 / 4 := Real.sq_sqrt (by positivity)

/-- A point of the tube about the knot. -/
def tubePoint (q : ℝ × ℂ) : ℂ × ℂ × ℂ :=
  (turn (radius (Knot.radialShrink 1 q.2) * Real.cos q.1),
    turn (radius (Knot.radialShrink 1 q.2) * Real.sin q.1), Knot.radialShrink 1 q.2)

/-- The half angles on the tube. -/
theorem half_lt (q : ℝ × ℂ) : (radius (Knot.radialShrink 1 q.2) * Real.cos q.1) ^ 2 < 1 ∧
    (radius (Knot.radialShrink 1 q.2) * Real.sin q.1) ^ 2 < 1 := by
  have h := Knot.mul_normSq_radialShrink_lt zero_le_one q.2
  rw [one_mul, ← Complex.sq_norm] at h
  have h1 := radius_sq (Knot.radialShrink 1 q.2)
  have h2 := Real.sin_sq_add_cos_sq q.1
  rw [mul_pow, mul_pow, h1]
  constructor <;> nlinarith [sq_nonneg (Real.sin q.1), sq_nonneg (Real.cos q.1),
    sq_nonneg ‖Knot.radialShrink 1 q.2‖]

/-- The tube lies in the open book. -/
theorem tubePoint_mem (q : ℝ × ℂ) : tubePoint q ∈ carrier := by
  obtain ⟨h1, h2⟩ := half_lt q
  refine mem_carrier_iff.2 ⟨(norm_turn h1).1, (norm_turn h2).1, ?_⟩
  show ‖turn _ - 1‖ ^ 2 + ‖turn _ - 1‖ ^ 2 = 1 / 4 + ‖Knot.radialShrink 1 q.2‖ ^ 2
  rw [(norm_turn h1).2, (norm_turn h2).2]
  linear_combination 4 * radius (Knot.radialShrink 1 q.2) ^ 2 * Real.sin_sq_add_cos_sq q.1 +
    4 * radius_sq (Knot.radialShrink 1 q.2)

/-- Points of the circle move smoothly with the sine of the half angle. -/
theorem contDiffAt_turn {x : ℝ} (hx : x ^ 2 < 1) : ContDiffAt ℝ ∞ turn x := by
  have h : ContDiffAt ℝ ∞ (fun x : ℝ => √(1 - x ^ 2)) x :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by simp only [id]; linarith)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2)))).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((contDiffAt_const.mul contDiffAt_id).mul h)).mul contDiffAt_const)

/-- The distances are smooth. -/
theorem contDiff_radius : ContDiff ℝ ∞ radius :=
  (contDiff_const.add ((contDiff_norm_sq ℝ).div_const 4)).sqrt fun w => by positivity

/-- The tube is smooth. -/
theorem contDiff_tubePoint : ContDiff ℝ ∞ tubePoint := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℂ => Knot.radialShrink 1 q.2 :=
    Knot.contDiff_radialShrink contDiff_const contDiff_snd fun _ => zero_le_one
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  obtain ⟨h1, h2⟩ := half_lt q
  exact ((contDiffAt_turn h1).comp q ((contDiff_radius.comp hs).mul
    (Real.contDiff_cos.comp contDiff_fst)).contDiffAt).prodMk (((contDiffAt_turn h2).comp q
      ((contDiff_radius.comp hs).mul (Real.contDiff_sin.comp contDiff_fst)).contDiffAt).prodMk
        hs.contDiffAt)

/-- The tube as a map to the open book. -/
def tubeMap (q : ℝ × ℂ) : carrier := ⟨tubePoint q, tubePoint_mem q⟩

/-- The tube is smooth in the open book. -/
theorem contMDiff_tubeMap : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ tubeMap := fun _ =>
  isSubmersiveLevelSet.contMDiffAt_of_val finrank_eq
    (Continuous.subtype_mk contDiff_tubePoint.continuous _).continuousAt
    contDiff_tubePoint.contMDiff.contMDiffAt

/-- The coordinates of a point of the tube. -/
def coordinates (p : ℂ × ℂ × ℂ) : ℂ × ℂ :=
  ((radius p.2.2)⁻¹ • ((halfSine p.1 : ℂ) + (halfSine p.2.1 : ℂ) * Complex.I),
    Knot.radialGrow 1 p.2.2)

/-- The coordinates of the tube are found back. -/
theorem coordinates_tubePoint (q : ℝ × ℂ) :
    coordinates (tubePoint q) = (Complex.exp (q.1 * Complex.I), q.2) := by
  obtain ⟨h1, h2⟩ := half_lt q
  refine Prod.ext ?_ (Knot.radialGrow_radialShrink zero_le_one q.2)
  have h := (radius_pos (Knot.radialShrink 1 q.2)).ne'
  show (radius (Knot.radialShrink 1 q.2))⁻¹ • ((halfSine (turn _) : ℂ) + _ * Complex.I) = _
  rw [show halfSine (tubePoint q).2.1 = _ from halfSine_turn h2, halfSine_turn h1,
    Complex.exp_mul_I, Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  have h' : (radius (Knot.radialShrink 1 q.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
  field_simp

/-- The tube is immersed. -/
theorem injective_mfderiv_tubeMap (q : ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) tubeMap q) := by
  obtain ⟨h1, h2⟩ := half_lt q
  let φ : ℂ × ℂ × ℂ → ℝ × ℂ := fun p =>
    ((Complex.exp (-(q.1 * Complex.I)) * (coordinates p).1).im, (coordinates p).2)
  have hh {x : ℝ} (hx : x ^ 2 < 1) : DifferentiableAt ℝ halfSine (turn x) := by
    have h3 : turn x ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff, (turn_re_im x).1, (turn_re_im x).2]
      by_cases h : x = 0
      · simp [h]
      · exact .inr (mul_ne_zero (mul_ne_zero two_ne_zero h) (Real.sqrt_pos.2 (by linarith)).ne')
    have h4 : DifferentiableAt ℝ (fun a => Complex.imCLM (Complex.log a)) (turn x) :=
      Complex.imCLM.differentiableAt.comp _ ((Complex.differentiableAt_log h3).restrictScalars ℝ)
    show DifferentiableAt ℝ (fun a : ℂ => Real.sin (a.arg / 2)) (turn x)
    simpa only [Complex.imCLM_apply, Complex.log_im, ← div_eq_mul_inv] using (h4.mul_const 2⁻¹).sin
  have hφ : DifferentiableAt ℝ φ (tubePoint q) := by
    have ha : DifferentiableAt ℝ (fun p : ℂ × ℂ × ℂ => halfSine p.1) (tubePoint q) :=
      DifferentiableAt.comp (g := halfSine) _ (hh h1) differentiableAt_fst
    have hb : DifferentiableAt ℝ (fun p : ℂ × ℂ × ℂ => halfSine p.2.1) (tubePoint q) :=
      DifferentiableAt.comp (g := halfSine) _ (hh h2)
        (differentiableAt_fst.comp _ differentiableAt_snd)
    have hw : DifferentiableAt ℝ (fun p : ℂ × ℂ × ℂ => p.2.2) (tubePoint q) :=
      differentiableAt_snd.comp _ differentiableAt_snd
    have hR : DifferentiableAt ℝ (fun p : ℂ × ℂ × ℂ => (radius p.2.2)⁻¹) (tubePoint q) :=
      ((contDiff_radius.differentiable (by simp) _).comp (tubePoint q) hw).inv (radius_pos _).ne'
    have hG : DifferentiableAt ℝ (fun p : ℂ × ℂ × ℂ => Knot.radialGrow 1 p.2.2) (tubePoint q) :=
      DifferentiableAt.comp (g := Knot.radialGrow 1) (tubePoint q) (Knot.differentiableAt_radialGrow
        (Knot.mul_normSq_radialShrink_lt zero_le_one q.2)) hw
    have hC (f : ℂ × ℂ × ℂ → ℝ) (hf : DifferentiableAt ℝ f (tubePoint q)) :
        DifferentiableAt ℝ (fun p => (f p : ℂ)) (tubePoint q) :=
      Complex.ofRealCLM.differentiableAt.comp _ hf
    exact (Complex.imCLM.differentiableAt.comp _ ((hR.smul ((hC _ ha).add
      ((hC _ hb).mul_const _))).const_mul _)).prodMk hG
  have hc : φ ∘ tubePoint = fun p : ℝ × ℂ => (Real.sin (p.1 - q.1), p.2) := by
    funext p
    show ((Complex.exp _ * (coordinates (tubePoint p)).1).im, (coordinates (tubePoint p)).2) = _
    rw [coordinates_tubePoint, ← Complex.exp_add, show -((q.1 : ℂ) * Complex.I) + p.1 * Complex.I =
      ((p.1 - q.1 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  have hd : HasFDerivAt (φ ∘ tubePoint) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) q := by
    rw [hc]
    have h3 : HasDerivAt (fun t : ℝ => Real.sin (t - q.1)) 1 q.1 := by
      simpa using ((hasDerivAt_id q.1).sub_const q.1).sin
    exact ((h3.hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd).congr_fderiv
      (by ext <;> simp)
  have hm := mfderiv_comp q (g := φ ∘ (Subtype.val : carrier → ℂ × ℂ × ℂ))
    (hφ.mdifferentiableAt.comp (tubeMap q) ((contMDiff_val _).mdifferentiableAt (by simp)))
    ((contMDiff_tubeMap q).mdifferentiableAt (by simp))
  have hm' := hm.symm.trans hd.hasMFDerivAt.mfderiv
  exact Function.LeftInverse.injective (g := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ)
    (φ ∘ (Subtype.val : carrier → ℂ × ℂ × ℂ)) (tubeMap q)) fun v => DFunLike.congr_fun hm' v

/-- The tube is embedded. -/
theorem tubeMap_injective {s t : ℝ} {w w' : ℂ} (h : tubeMap (s, w) = tubeMap (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 := congrArg (fun p : carrier => coordinates p) h
  simp only [tubeMap, coordinates_tubePoint, Prod.mk.injEq] at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1.1
  refine ⟨h1.2, k, ?_⟩
  have h2 : ((s - t : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hk
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2

/-- The tube is periodic. -/
theorem tubeMap_periodic (t : ℝ) (w : ℂ) : tubeMap (t + 2 * Real.pi, w) = tubeMap (t, w) :=
  Subtype.ext (by simp [tubeMap, tubePoint])

/-- The tube is smooth on the product. -/
theorem contMDiff_tubeMap_prod : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tubeMap := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_tubeMap

/-- The tube is immersed on the product. -/
theorem injective_mfderiv_tubeMap_prod (q : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) tubeMap q) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact injective_mfderiv_tubeMap q

/-- **The knot**: the points with `w = 0`. -/
def knot : Knot.Link (𝓡 3) carrier 1 where
  toFun _ t := tubeMap (t, 0)
  contMDiff' _ := Knot.Tube.contMDiff_comp_curve contMDiff_tubeMap_prod contDiff_id contDiff_const
  periodic' _ t := tubeMap_periodic t 0
  mfderiv_ne_zero' _ t := Knot.Tube.mfderiv_comp_ne_zero contMDiff_tubeMap_prod (hasDerivAt_id t)
    (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (injective_mfderiv_tubeMap_prod _)
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, (tubeMap_injective h).2⟩

/-- **The tube** about the knot. -/
def tube : Knot.Tube knot where
  toFun _ := tubeMap
  contMDiff' _ := contMDiff_tubeMap_prod
  periodic' _ := tubeMap_periodic
  mfderiv_injective' _ := injective_mfderiv_tubeMap_prod
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, tubeMap_injective h⟩
  core' _ _ := rfl

/-- The open book has an orientation for which the tube is positive. -/
theorem exists_preservesOrientation :
    ∃ o : Manifold.Orientation (𝓡 3) carrier, tube.PreservesOrientation o := by
  have : IsManifold (𝓡 3) 1 carrier := .of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := isSubmersiveLevelSet.nonempty_orientation finrank_eq
  rcases tube.preserves_or_preserves_neg 0 o Manifold3.stdOrientationRealComplex with h | h
  · exact ⟨o, fun i => Subsingleton.elim 0 i ▸ h⟩
  · exact ⟨-o, fun i => Subsingleton.elim 0 i ▸ h⟩

/-- A point of the circle is found back from the sine of its half angle. -/
theorem turn_halfSine {a : ℂ} (ha : ‖a‖ ^ 2 = 1) :
    turn (halfSine a) = a ∧ 4 * halfSine a ^ 2 = ‖a - 1‖ ^ 2 := by
  have h1 : ‖a‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 ha
  have h2 : a.re = 1 - 2 * halfSine a ^ 2 := by
    have h := Complex.cos_arg (norm_ne_zero_iff.1 (h1 ▸ one_ne_zero))
    rw [halfSine, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero, h, h1]
    ring
  have h3 : a.im = 2 * halfSine a * √(1 - halfSine a ^ 2) := by
    have h := Complex.sin_arg a
    rw [halfSine, ← Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [Complex.neg_pi_lt_arg a])
      (by linarith [Complex.arg_le_pi a]), ← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero, h, h1,
      div_one]
  refine ⟨Complex.ext ((turn_re_im _).1.trans h2.symm) ((turn_re_im _).2.trans h3.symm), ?_⟩
  rw [Complex.sq_norm, Complex.normSq_apply] at ha ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination -ha + 2 * h2

/-- **The knot** is made of the points with `w = 0`. -/
theorem mem_knot_iff {p : carrier} : p ∈ knot.carrier ↔ p.1.2.2 = 0 := by
  constructor
  · intro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    exact Knot.radialShrink_zero 1
  · intro h
    obtain ⟨ha, hb, hw⟩ := mem_carrier_iff.1 p.2
    rw [h, norm_zero] at hw
    obtain ⟨ha1, ha2⟩ := turn_halfSine ha
    obtain ⟨hb1, hb2⟩ := turn_halfSine hb
    set z : ℂ := ⟨halfSine p.1.1, halfSine p.1.2.1⟩ with hz
    have hr : ‖z‖ = radius 0 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (radius_pos _).le, radius_sq, Complex.sq_norm,
        Complex.normSq_apply, norm_zero]
      simp only [hz]
      linarith
    refine mem_iUnion.2 ⟨0, z.arg, Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · show turn (radius (Knot.radialShrink 1 0) * Real.cos z.arg) = _
      rw [Knot.radialShrink_zero, ← hr, Complex.norm_mul_cos_arg, ha1]
    · show turn (radius (Knot.radialShrink 1 0) * Real.sin z.arg) = _
      rw [Knot.radialShrink_zero, ← hr, Complex.norm_mul_sin_arg, hb1]
    · exact (Knot.radialShrink_zero 1).trans h.symm

/-! ### The angle and the rotations -/

/-- The rotations of the last coordinate. -/
def rotate (c : Circle) (p : carrier) : carrier :=
  ⟨(p.1.1, p.1.2.1, c * p.1.2.2), mem_carrier_iff.2 (by
    simpa only [norm_mul, Circle.norm_coe, one_mul] using mem_carrier_iff.1 p.2)⟩

/-- The rotations are smooth. -/
theorem contMDiff_rotate :
    ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ fun q : Circle × carrier => rotate q.1 q.2 := by
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ fun q : Circle × carrier => q.2.1 :=
    contMDiff_val.comp contMDiff_snd
  have h2 : ContMDiff ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun q : Circle × carrier => (q.1 : ℂ) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have h3 : ContMDiff ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞
      fun q : Circle × carrier => ((rotate q.1 q.2 : carrier) : ℂ × ℂ × ℂ) := by
    have h4 : ContDiff ℝ ∞ fun x : ℂ × ℂ × ℂ × ℂ => (x.2.1, x.2.2.1, x.1 * x.2.2.2) := by fun_prop
    exact h4.contMDiff.comp (h2.prodMk_space h1)
  exact fun q => isSubmersiveLevelSet.contMDiffAt_of_val finrank_eq
    (continuous_induced_rng.2 h3.continuous).continuousAt (h3 q)

/-- The angle of the last coordinate. -/
def angle (p : carrier) : ℂ := p.1.2.2 / (‖p.1.2.2‖ : ℂ)

/-- Off the knot the angle is a smooth map to the circle. -/
theorem contMDiffAt_angle {p : carrier} (hp : p ∉ knot.carrier) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ angle p ∧ ‖angle p‖ = 1 := by
  rw [mem_knot_iff] at hp
  constructor
  · have h : ContDiffAt ℝ ∞ (fun z : ℂ => z * (‖z‖ : ℂ)⁻¹) p.1.2.2 :=
      contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ hp)).inv
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)))
    exact (h.comp p.1 (contDiff_snd.comp contDiff_snd).contDiffAt).contMDiffAt.comp p
      (contMDiff_val p)
  · rw [angle, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hp)]

/-- The rotations turn the angle. -/
theorem angle_rotate (c : Circle) (p : carrier) : angle (rotate c p) = c * angle p := by
  show (c : ℂ) * p.1.2.2 / (‖(c : ℂ) * p.1.2.2‖ : ℂ) = c * (p.1.2.2 / (‖p.1.2.2‖ : ℂ))
  rw [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

/-- The rotations turn the tube. -/
theorem rotate_tube (c : Circle) (t : ℝ) (w : ℂ) :
    rotate c (tube 0 (t, w)) = tube 0 (t, c * w) := by
  have h : Knot.radialShrink 1 (c * w) = c * Knot.radialShrink 1 w := by
    simp [Knot.radialShrink, mul_left_comm]
  have h1 (z : ℂ) : radius (c * z) = radius z := by
    rw [radius, norm_mul, Circle.norm_coe, one_mul]
    rfl
  refine Subtype.ext ?_
  show _ = (turn (radius (Knot.radialShrink 1 (c * w)) * _),
    turn (radius (Knot.radialShrink 1 (c * w)) * _), Knot.radialShrink 1 (c * w))
  rw [h, h1]
  rfl

/-- On the tube the angle is the direction of the disc coordinate. -/
theorem angle_tube (t : ℝ) (w : ℂ) : angle (tube 0 (t, w)) = w / (‖w‖ : ℂ) := by
  show (_ • w : ℂ) / (‖(_ • w : ℂ)‖ : ℂ) = _
  have h : 0 < (√(1 + 1 * Complex.normSq w))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg w]))
  rw [norm_smul, Real.norm_of_nonneg h.le, Complex.real_smul, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 h.ne')]

/-- The last coordinate on the page over a point of the torus. -/
def height (x : Circle × Circle) : ℝ := √(‖(x.1 : ℂ) - 1‖ ^ 2 + ‖(x.2 : ℂ) - 1‖ ^ 2 - 1 / 4)

/-- **The page** is a torus with a hole. -/
theorem isOfType_page : Surface.IsOfType ↥(knot.carrier ∪ {p | angle p = 1}) 1 1 0 := by
  have h0 (p : carrier) : p ∈ knot.carrier ∪ {p | angle p = 1} ↔ p.1.2.2 = (‖p.1.2.2‖ : ℂ) := by
    rw [mem_union, mem_knot_iff]
    show _ ∨ _ / _ = _ ↔ _
    rcases eq_or_ne p.1.2.2 0 with h | h
    · simp [h]
    · rw [or_iff_right h, div_eq_one_iff_eq (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]
  have hc (p : carrier) : ‖p.1.1‖ = 1 ∧ ‖p.1.2.1‖ = 1 := by
    obtain ⟨ha, hb, -⟩ := mem_carrier_iff.1 p.2
    exact ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ha,
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hb⟩
  let e : ↥(knot.carrier ∪ {p | angle p = 1}) ≃ₜ ↥InstantonFloer.torusWithHole :=
    { toFun p := ⟨(⟨p.1.1.1, mem_sphere_zero_iff_norm.2 (hc p.1).1⟩,
          ⟨p.1.1.2.1, mem_sphere_zero_iff_norm.2 (hc p.1).2⟩), by
        have h := (mem_carrier_iff.1 p.1.2).2.2
        show 1 / 4 ≤ ‖p.1.1.1 - 1‖ ^ 2 + ‖p.1.1.2.1 - 1‖ ^ 2
        nlinarith [sq_nonneg ‖p.1.1.2.2‖]⟩
      invFun x := ⟨⟨(x.1.1, x.1.2, (height x.1 : ℂ)), mem_carrier_iff.2 (by
          have h : (1 : ℝ) / 4 ≤ ‖(x.1.1 : ℂ) - 1‖ ^ 2 + ‖(x.1.2 : ℂ) - 1‖ ^ 2 := x.2
          simp only [Circle.norm_coe, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, height,
            Real.sq_sqrt (sub_nonneg.2 h)]
          simp)⟩, (h0 _).2 (by
            show (height x.1 : ℂ) = (‖(height x.1 : ℂ)‖ : ℂ)
            rw [Complex.norm_real, height, Real.norm_of_nonneg (Real.sqrt_nonneg _)])⟩
      left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl (by
        have h := (mem_carrier_iff.1 p.1.2).2.2
        refine Eq.trans (congrArg Complex.ofReal ?_) ((h0 _).1 p.2).symm
        show √(‖p.1.1.1 - 1‖ ^ 2 + ‖p.1.1.2.1 - 1‖ ^ 2 - 1 / 4) = _
        rw [h, add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _)]))))
      right_inv x := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        unfold height
        fun_prop }
  exact Published3.isOfType_torusWithHole.of_homeomorph e.symm

end Supplements.TorusBook

end
