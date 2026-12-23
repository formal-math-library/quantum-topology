/-
A height on the solid torus with four longitudinal sutures.
-/
import Canon.Sutured.Models.FourSutures.Field

/-!
# A height on the solid torus with four longitudinal sutures

The height is an increasing function of the saddle `2 w₀ w₁` on the disc, lifted near the core
towards the point `1` of the circle and lowered towards `-1`.  It increases along the field, which
is so a gradient-like field with one zero of index one and one of index two.

## Main definitions

* `Sutured.FourSutures.height`: the height.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Manifold Manifold3

noncomputable section

namespace Sutured.FourSutures

open SolidTorusExample (re_sq_add_im_sq)
open Sutured.Test (hasDerivAt_expNegInvGlue exists_deriv_expNegInvGlue expNegInvGlue_sub_lt)

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The saddle, lifted near the core. -/
def lifted (q : ℂ × E2) : ℝ :=
  saddle q.2 + expNegInvGlue (1 / 2 - sqNorm q.2) * q.1.re / 4

/-- A function of the disc that is positive off its boundary. -/
def wall (w : E2) : ℝ := 1 - rise (sqNorm w) * sqNorm w

/-- The height as a function of the coordinates. -/
def pairHeight (q : ℂ × E2) : ℝ :=
  (expNegInvGlue ((Real.sqrt 2)⁻¹ + lifted q) - expNegInvGlue ((Real.sqrt 2)⁻¹ - lifted q)) /
    (2 * wall q.2 + (expNegInvGlue ((Real.sqrt 2)⁻¹ + lifted q) +
      expNegInvGlue ((Real.sqrt 2)⁻¹ - lifted q)))

/-- The height. -/
def height (p : SolidTorus) : ℝ := pairHeight (pair p)

/-- The slope of the smooth function is at most two. -/
theorem slope_expNegInvGlue_le {x d : ℝ} (h : HasDerivAt expNegInvGlue d x) : 0 ≤ d ∧ d ≤ 2 := by
  obtain ⟨d', h', h0, -, hz⟩ := exists_deriv_expNegInvGlue x
  obtain rfl := h.unique h'
  refine ⟨h0, ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · rw [hz hx]; exact zero_le_two
  · rw [h.unique (hasDerivAt_expNegInvGlue hx)]
    have h1 := Real.quadratic_le_exp_of_nonneg (inv_nonneg.2 hx.le)
    rw [Real.exp_neg, div_le_iff₀ (by positivity), inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans ?_ h1
    have : (2 * x ^ 2)⁻¹ = x⁻¹ ^ 2 / 2 := by field_simp
    rw [this]
    have := inv_pos.2 hx
    linarith

theorem wall_nonneg {w : E2} (hw : ‖w‖ ≤ 1) : 0 ≤ wall w := by
  have h1 := rise_mem (sqNorm w)
  have h2 := sqNorm_le_one hw
  have h3 : 0 ≤ sqNorm w := by rw [sqNorm_eq]; positivity
  unfold wall
  nlinarith [h1.1, h1.2]

theorem denom_pos {q : ℂ × E2} (hw : ‖q.2‖ ≤ 1) :
    0 < 2 * wall q.2 + (expNegInvGlue ((Real.sqrt 2)⁻¹ + lifted q) +
      expNegInvGlue ((Real.sqrt 2)⁻¹ - lifted q)) := by
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have h0 := wall_nonneg hw
  have h1 := expNegInvGlue.nonneg ((Real.sqrt 2)⁻¹ + lifted q)
  have h2 := expNegInvGlue.nonneg ((Real.sqrt 2)⁻¹ - lifted q)
  rcases le_or_gt 0 (lifted q) with h | h
  · linarith [expNegInvGlue.pos_of_pos (show 0 < (Real.sqrt 2)⁻¹ + lifted q by linarith)]
  · linarith [expNegInvGlue.pos_of_pos (show 0 < (Real.sqrt 2)⁻¹ - lifted q by linarith)]

theorem height_mem (p : SolidTorus) : height p ∈ Icc (-1 : ℝ) 1 := by
  have hw := (SolidTorus.disc p).norm_val_le
  have h := denom_pos (q := pair p) hw
  have h0 := wall_nonneg hw
  have h1 := expNegInvGlue.nonneg ((Real.sqrt 2)⁻¹ + lifted (pair p))
  have h2 := expNegInvGlue.nonneg ((Real.sqrt 2)⁻¹ - lifted (pair p))
  rw [height, pairHeight, mem_Icc, le_div_iff₀ h, div_le_iff₀ h]
  have h0' : 0 ≤ wall (pair p).2 := h0
  constructor <;> linarith

/-- The height has the sign of the lifted saddle. -/
theorem height_pos_iff (p : SolidTorus) : 0 < height p ↔ 0 < lifted (pair p) := by
  have h := denom_pos (q := pair p) (SolidTorus.disc p).norm_val_le
  rw [height, pairHeight, div_pos_iff_of_pos_right h, sub_pos]
  refine ⟨fun h1 => ?_, expNegInvGlue_sub_lt⟩
  by_contra h2
  rcases (not_lt.1 h2).lt_or_eq with h3 | h3
  · have := expNegInvGlue_sub_lt (neg_pos.2 h3)
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
    exact lt_asymm h1 this
  · rw [h3] at h1; simp at h1

theorem height_neg_iff (p : SolidTorus) : height p < 0 ↔ lifted (pair p) < 0 := by
  have h := denom_pos (q := pair p) (SolidTorus.disc p).norm_val_le
  rw [height, pairHeight, div_lt_iff₀ h, zero_mul, sub_neg]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · by_contra h2
    rcases (not_lt.1 h2).lt_or_eq with h3 | h3
    · exact lt_asymm h1 (expNegInvGlue_sub_lt h3)
    · rw [← h3] at h1; simp at h1
  · have := expNegInvGlue_sub_lt (neg_pos.2 h1)
    rwa [sub_neg_eq_add, ← sub_eq_add_neg] at this

theorem height_eq_zero_iff (p : SolidTorus) : height p = 0 ↔ lifted (pair p) = 0 := by
  have h1 := height_pos_iff p
  have h2 := height_neg_iff p
  constructor
  · intro h
    rw [h] at h1 h2
    exact le_antisymm (not_lt.1 fun h => lt_irrefl _ (h1.2 h))
      (not_lt.1 fun h => lt_irrefl _ (h2.2 h))
  · intro h
    rw [h] at h1 h2
    exact le_antisymm (not_lt.1 fun h => lt_irrefl _ (h1.1 h))
      (not_lt.1 fun h => lt_irrefl _ (h2.1 h))

theorem contDiff_lifted : ContDiff ℝ ∞ lifted :=
  (contDiff_saddle.comp contDiff_snd).add (((expNegInvGlue.contDiff.comp
    (contDiff_const.sub (contDiff_sqNorm.comp contDiff_snd))).mul
      (Complex.reCLM.contDiff.comp contDiff_fst)).div_const _)

theorem contDiff_wall : ContDiff ℝ ∞ wall :=
  contDiff_const.sub ((contDiff_rise.comp contDiff_sqNorm).mul contDiff_sqNorm)

theorem contDiffAt_pairHeight {q : ℂ × E2} (hw : ‖q.2‖ ≤ 1) : ContDiffAt ℝ ∞ pairHeight q := by
  have h1 : ContDiff ℝ ∞ fun q => expNegInvGlue ((Real.sqrt 2)⁻¹ + lifted q) :=
    expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_lifted)
  have h2 : ContDiff ℝ ∞ fun q => expNegInvGlue ((Real.sqrt 2)⁻¹ - lifted q) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_lifted)
  exact (h1.sub h2).contDiffAt.div ((contDiff_const.mul (contDiff_wall.comp contDiff_snd)).add
    (h1.add h2)).contDiffAt (denom_pos hw).ne'

theorem contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height := fun p => by
  have h : ContDiffAt ℝ ∞ pairHeight (pair p) :=
    contDiffAt_pairHeight (SolidTorus.disc p).norm_val_le
  exact h.comp_contMDiffAt (contMDiff_pair p)

/-! ### The derivative along the field -/

/-- The rates of the squared norm, the saddle and the real part of the circle coordinate. -/
theorem hasDerivAt_rates (p : SolidTorus) :
    HasDerivAt (fun s : ℝ => sqNorm (pair p + s • velocity (pair p)).2)
        (2 * (saddle (pair p).2 - bend (pair p).2 * sqNorm (pair p).2)) 0 ∧
      HasDerivAt (fun s : ℝ => saddle (pair p + s • velocity (pair p)).2)
        (2 * (sqNorm (pair p).2 - bend (pair p).2 * saddle (pair p).2)) 0 ∧
      HasDerivAt (fun s : ℝ => (pair p + s • velocity (pair p)).1.re)
        (fade (sqNorm (pair p).2) * (pair p).1.im ^ 2) 0 := by
  set q := pair p with hq
  have h : ∀ i, HasDerivAt (fun s : ℝ => (q + s • velocity q).2 i) ((velocity q).2 i) 0 := by
    intro i
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((velocity q).2 i)).const_add (q.2 i)
  have e : ∀ i, (q + (0 : ℝ) • velocity q).2 i = q.2 i := fun i => by simp
  refine ⟨(((h 0).pow 2).add ((h 1).pow 2)).congr_deriv ?_,
    (((h 0).mul (h 1)).const_mul 2).congr_deriv ?_, ?_⟩
  · rw [e 0, e 1]
    simp only [velocity, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold saddle sqNorm
    ring
  · rw [e 0, e 1]
    simp only [velocity, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold saddle sqNorm
    ring
  · have h2 : HasDerivAt (fun s : ℝ => q.1.re + s * (velocity q).1.re) ((velocity q).1.re) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((velocity q).1.re)).const_add q.1.re
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)
    simp [velocity]
    ring

/-- The lifted saddle increases along the field. -/
theorem exists_deriv_lifted (p : SolidTorus) (hp : field p ≠ 0) :
    ∃ d, 0 < d ∧ HasDerivAt (fun s : ℝ => lifted (pair p + s • velocity (pair p))) d 0 := by
  obtain ⟨hN, hS, hR⟩ := hasDerivAt_rates p
  set q := pair p with hq
  have hw : ‖q.2‖ ≤ 1 := (SolidTorus.disc p).norm_val_le
  have e0 : q + (0 : ℝ) • velocity q = q := by simp
  obtain ⟨g, hg, hg0, -, hgz⟩ := exists_deriv_expNegInvGlue (1 / 2 - sqNorm q.2)
  have hg2 := (slope_expNegInvGlue_le hg).2
  have hG : HasDerivAt (fun s : ℝ => expNegInvGlue (1 / 2 - sqNorm (q + s • velocity q).2))
      (g * -(2 * (saddle q.2 - bend q.2 * sqNorm q.2))) 0 :=
    HasDerivAt.comp (h₂ := expNegInvGlue) (0 : ℝ) (by rw [e0]; exact hg) (hN.const_sub (1 / 2))
  refine ⟨_, ?_, hS.add ((hG.mul hR).div_const 4)⟩
  rw [e0]
  have habs := abs_saddle_le q.2
  have hre : |q.1.re| ≤ 1 := by
    have := re_sq_add_im_sq (SolidTorus.angle p)
    exact (sq_le_one_iff_abs_le_one _).1 (by
      show (SolidTorus.angle p : ℂ).re ^ 2 ≤ 1
      nlinarith [sq_nonneg (SolidTorus.angle p : ℂ).im])
  have hN1 := sqNorm_le_one hw
  have hN0 : 0 ≤ sqNorm q.2 := by rw [sqNorm_eq]; positivity
  rcases le_or_gt (sqNorm q.2) (1 / 2) with h | h
  · have hb : bend q.2 = 0 := by rw [bend, rise_of_le h, zero_mul]
    rw [hb]
    have h1 : |saddle q.2 * q.1.re| ≤ sqNorm q.2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (saddle q.2), abs_nonneg q.1.re]
    have h2 : g * (saddle q.2 * q.1.re) ≤ 2 * sqNorm q.2 := by
      nlinarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
    have h3 := expNegInvGlue.nonneg (1 / 2 - sqNorm q.2)
    have h4 : 0 ≤ expNegInvGlue (1 / 2 - sqNorm q.2) * (fade (sqNorm q.2) * q.1.im ^ 2) :=
      mul_nonneg h3 (mul_nonneg (fade_nonneg _) (sq_nonneg _))
    rcases hN0.lt_or_eq with h5 | h5
    · nlinarith
    · have hw0 : q.2 = 0 := by
        rw [sqNorm_eq] at h5
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5.symm)
      have him : q.1.im ≠ 0 := fun h => hp ((field_eq_zero_iff p).2 ⟨hw0, h⟩)
      have h6 : 0 < expNegInvGlue (1 / 2 - sqNorm q.2) * (fade (sqNorm q.2) * q.1.im ^ 2) := by
        rw [← h5, fade_of_le (by norm_num), one_mul]
        exact mul_pos (expNegInvGlue.pos_of_pos (by norm_num)) (by positivity)
      nlinarith
  · rw [hgz (by linarith), expNegInvGlue.zero_of_nonpos (by linarith)]
    have h1 : bend q.2 * saddle q.2 ≤ weight q.2 * saddle q.2 ^ 2 := by
      have h2 : 0 ≤ weight q.2 * saddle q.2 ^ 2 := mul_nonneg (weight_nonneg _) (sq_nonneg _)
      rw [bend, mul_assoc, mul_assoc, ← sq]
      exact mul_le_of_le_one_left h2 (rise_mem _).2
    have h2 : saddle q.2 ^ 2 ≤ sqNorm q.2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (saddle q.2)]
    have h3 : weight q.2 * saddle q.2 ^ 2 < sqNorm q.2 := by
      rcases le_or_gt (saddle q.2 ^ 2) (1 / 2) with h' | h'
      · rw [weight_of_le h']; linarith
      · nlinarith [weight_lt_one h']
    linarith

/-- The rate of the wall has the opposite sign of the saddle. -/
theorem exists_deriv_wall (p : SolidTorus) :
    ∃ ρ, 0 ≤ ρ ∧ (sqNorm (pair p).2 ≤ 1 / 2 → ρ = 0) ∧ (sqNorm (pair p).2 = 1 → 0 < ρ) ∧
      HasDerivAt (fun s : ℝ => wall (pair p + s • velocity (pair p)).2)
        (-(ρ * (2 * (saddle (pair p).2 - bend (pair p).2 * sqNorm (pair p).2)))) 0 := by
  obtain ⟨hN, -, -⟩ := hasDerivAt_rates p
  set q := pair p with hq
  have e0 : q + (0 : ℝ) • velocity q = q := by simp
  have hN0 : 0 ≤ sqNorm q.2 := by rw [sqNorm_eq]; positivity
  have hr : HasDerivAt rise (deriv rise (sqNorm q.2)) (sqNorm q.2) :=
    (contDiff_rise.differentiable (by simp) _).hasDerivAt
  have hmono : Monotone rise := fun a b h => Real.smoothTransition.monotone (by linarith)
  have hd : 0 ≤ deriv rise (sqNorm q.2) := hmono.deriv_nonneg
  have hR : HasDerivAt (fun s : ℝ => rise (sqNorm (q + s • velocity q).2))
      (deriv rise (sqNorm q.2) * (2 * (saddle q.2 - bend q.2 * sqNorm q.2))) 0 :=
    HasDerivAt.comp (h₂ := rise) (0 : ℝ) (by rw [e0]; exact hr) hN
  refine ⟨deriv rise (sqNorm q.2) * sqNorm q.2 + rise (sqNorm q.2),
    add_nonneg (mul_nonneg hd hN0) (rise_mem _).1, fun h => ?_, fun h => ?_,
    ((hR.mul hN).const_sub 1).congr_deriv ?_⟩
  · have : deriv rise (sqNorm q.2) = 0 := by
      refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      rw [rise_of_le h]
      exact (rise_mem s).1
    rw [this, rise_of_le h, zero_mul, add_zero]
  · rw [h] at hd ⊢
    rw [rise_one]
    linarith
  · rw [e0]
    ring

/-- The height increases along the field off its zeros and the edges of the bands. -/
theorem mfderiv_height_pos (p : SolidTorus) (h0 : field p ≠ 0)
    (hp : ‖(SolidTorus.disc p).val‖ = 1 → saddle (SolidTorus.disc p).val ^ 2 ≠ 1 / 2) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p (field p)) := by
  obtain ⟨d, hd, hL⟩ := exists_deriv_lifted p h0
  obtain ⟨ρ, hρ, hρ0, hρ1, hW⟩ := exists_deriv_wall p
  have hw : ‖(pair p).2‖ ≤ 1 := (SolidTorus.disc p).norm_val_le
  have hD := (contDiffAt_pairHeight hw).differentiableAt (by simp)
  have hden := denom_pos hw
  have hwall := wall_nonneg hw
  have hcpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hc2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set c := (Real.sqrt 2)⁻¹ with hc
  set q := pair p with hq
  have e0 : q + (0 : ℝ) • velocity q = q := by simp
  obtain ⟨k, hk, hk0, hkpos, hkz⟩ := exists_deriv_expNegInvGlue (c - lifted q)
  obtain ⟨l, hl, hl0, hlpos, hlz⟩ := exists_deriv_expNegInvGlue (c + lifted q)
  have hA : HasDerivAt (fun s : ℝ => expNegInvGlue (c + lifted (q + s • velocity q))) (l * d) 0 :=
    HasDerivAt.comp (h₂ := expNegInvGlue) (0 : ℝ) (by rw [e0]; exact hl) (hL.const_add c)
  have hB : HasDerivAt (fun s : ℝ => expNegInvGlue (c - lifted (q + s • velocity q))) (k * -d) 0 :=
    HasDerivAt.comp (h₂ := expNegInvGlue) (0 : ℝ) (by rw [e0]; exact hk) (hL.const_sub c)
  have hQ := (hA.sub hB).div ((hW.const_mul 2).add (hA.add hB))
    (by simp only [Pi.add_apply, e0]; exact hden.ne')
  have key := mvfderiv_comp_pair (F := pairHeight) p hD hQ
  refine lt_of_lt_of_eq ?_ key.symm
  simp only [Pi.sub_apply, Pi.add_apply, e0]
  refine div_pos ?_ (pow_pos hden 2)
  set A := expNegInvGlue (c + lifted q) with hAd
  set B := expNegInvGlue (c - lifted q) with hBd
  have hA0 : 0 ≤ A := expNegInvGlue.nonneg _
  have hB0 : 0 ≤ B := expNegInvGlue.nonneg _
  set n := saddle q.2 - bend q.2 * sqNorm q.2 with hn
  refine lt_of_lt_of_eq (b := 2 * (d * (wall q.2 * (l + k) + l * B + k * A) +
    2 * (ρ * (n * (A - B))))) ?_ (by ring)
  -- the difference of the bumps has the sign of the lifted saddle
  have hsign : (0 < lifted q → 0 < A - B) ∧ (lifted q < 0 → A - B < 0) :=
    ⟨fun h => sub_pos.2 (expNegInvGlue_sub_lt h), fun h => by
      have := expNegInvGlue_sub_lt (neg_pos.2 h)
      rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
      exact sub_neg.2 this⟩
  have hN1 := sqNorm_le_one hw
  have hN0 : 0 ≤ sqNorm q.2 := by rw [sqNorm_eq]; positivity
  have hout : 1 / 2 ≤ sqNorm q.2 → lifted q = saddle q.2 := fun h => by
    rw [lifted, expNegInvGlue.zero_of_nonpos (by linarith)]
    ring
  have hn' : n = saddle q.2 * (1 - rise (sqNorm q.2) * (weight q.2 * sqNorm q.2)) := by
    rw [hn, bend]; ring
  have hwt : weight q.2 * sqNorm q.2 ≤ 1 := mul_le_one₀ (weight_le_one _) hN0 hN1
  have hwt0 : 0 ≤ weight q.2 * sqNorm q.2 := mul_nonneg (weight_nonneg _) hN0
  have hfac : 0 ≤ 1 - rise (sqNorm q.2) * (weight q.2 * sqNorm q.2) :=
    sub_nonneg.2 (mul_le_one₀ (rise_mem _).2 hwt0 hwt)
  have hT2 : 0 ≤ ρ * (n * (A - B)) := by
    rcases le_or_gt (sqNorm q.2) (1 / 2) with h | h
    · rw [hρ0 h, zero_mul]
    · refine mul_nonneg hρ ?_
      rw [hn', mul_assoc, mul_left_comm]
      refine mul_nonneg hfac ?_
      rw [hout h.le] at hsign
      rcases lt_trichotomy (saddle q.2) 0 with h' | h' | h'
      · exact (mul_pos_of_neg_of_neg h' (hsign.2 h')).le
      · rw [h', zero_mul]
      · exact (mul_pos h' (hsign.1 h')).le
  have hlk : 0 < l + k := by
    rcases le_or_gt 0 (lifted q) with h | h
    · linarith [hlpos (by linarith)]
    · linarith [hkpos (by linarith)]
  have hlB := mul_nonneg hl0 hB0
  have hkA := mul_nonneg hk0 hA0
  rcases hwall.lt_or_eq with hwa | hwa
  · have := mul_pos hd
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hwa hlk) hlB) hkA)
    linarith
  -- on the boundary
  have hN : sqNorm q.2 = 1 := by
    have h1 := rise_mem (sqNorm q.2)
    unfold wall at hwa
    nlinarith [h1.1, h1.2]
  have hn1 : ‖q.2‖ = 1 := by
    rw [sqNorm_eq] at hN
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hN
  have hls := hout (by rw [hN]; norm_num)
  rw [← hwa, zero_mul, zero_add]
  have hT1 := mul_nonneg hd.le (add_nonneg hlB hkA)
  rcases lt_or_ge (saddle q.2 ^ 2) (1 / 2) with h | h
  · have habs : |saddle q.2| < c := abs_lt_of_sq_lt_sq (by rw [hc2]; exact h) hcpos.le
    obtain ⟨h1, h2⟩ := abs_lt.1 habs
    have h3 : 0 < l * B := mul_pos (hlpos (by rw [hls]; linarith))
      (expNegInvGlue.pos_of_pos (by rw [hls]; linarith))
    have := mul_pos hd (add_pos_of_pos_of_nonneg h3 hkA)
    linarith
  · have h1 : 1 / 2 < saddle q.2 ^ 2 := lt_of_le_of_ne h (Ne.symm (hp hn1))
    have h2 : 0 < 1 - rise (sqNorm q.2) * (weight q.2 * sqNorm q.2) := by
      rw [hN, rise_one, one_mul, mul_one]
      exact sub_pos.2 (weight_lt_one h1)
    have h3 : 0 < saddle q.2 * (A - B) := by
      rw [hls] at hsign
      rcases lt_trichotomy (saddle q.2) 0 with h' | h' | h'
      · exact mul_pos_of_neg_of_neg h' (hsign.2 h')
      · rw [h'] at h1; norm_num at h1
      · exact mul_pos h' (hsign.1 h')
    have h4 : 0 < ρ * (n * (A - B)) := by
      refine mul_pos (hρ1 hN) ?_
      rw [hn', mul_assoc, mul_left_comm]
      exact mul_pos h2 h3
    linarith

end Sutured.FourSutures
