import Canon.Topology.Knot.RibbonTangle.Functor
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# Companions of the standard cup and cap

Sanity file of `Canon.Topology.Knot.RibbonTangle.Functor`, part cup-cap.

* Facts about Mathlib's smooth step `Real.smoothTransition` (symmetry, below `1/2` left of
  `1/2`, positive slope at `1/2`). The library has them in
  `Canon.Lemmas.Analysis.SmoothTransition`; they are restated here under the names this file uses
  and proved from the library's lemmas.
* (a) CONSTRUCTION: for every `Lab` and `a : Lab` a ribbon tangle `stdCupTangle a` with source
  `[]`, target `[(a, false), (a, true)]` that passes `IsStdCup`, and a ribbon tangle
  `stdCapTangle a` with source `[(a, true), (a, false)]`, target `[]` that passes `IsStdCap`;
  the fields `map_cup` and `map_cap` of `RibbonTangleFunctor` apply to them.
* (b) NON-INSTANCE: no ribbon tangle is both a standard cup and a standard cap.
* SIDE: the band of the cup (of the cap) lies in the plane `y = 0`, and the `y` component of
  `∂p/∂t × ∂p/∂s` is positive at every point with `s ≥ 0` (with `s ≤ 1`): the preferred side is
  the front `y > 0` all along the band.
* (c) WRONG VERSIONS CAPTURED: the piecewise linear clamp formulas for the cup and for the cap
  are met by no ribbon tangle; a band whose height near `t = 0` is neither `t` nor `1 - t` (in
  particular a smooth cup with height `1 - 2t` there) is the band of no ribbon tangle; with
  source `[]` the height near `t = 0` must be exactly `1 - t`.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2 and Theorem
1.3 (after Reshetikhin and Turaev, 1990).
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace RibbonTangle.CupCap

open Real

/-! ### The smooth step (the library's lemmas, restated) -/

/-- Symmetry of the smooth step:
`Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x`. -/
theorem smoothStep_one_sub (x : ℝ) : smoothTransition (1 - x) = 1 - smoothTransition x :=
  Real.smoothTransition_one_sub x

/-- Left of `1/2` the smooth step is below `1/2`. -/
theorem smoothStep_lt_half {x : ℝ} (hx : x < 1 / 2) : smoothTransition x < 1 / 2 :=
  Real.smoothTransition_lt_half hx

/-- The smooth step has a positive derivative at `1/2` (it is `2`). -/
theorem smoothStep_deriv_half_pos : 0 < deriv smoothTransition (1 / 2) := by
  rw [Real.smoothTransition_hasDerivAt_half.deriv]; norm_num

theorem smoothStep_differentiable : Differentiable ℝ smoothTransition :=
  (smoothTransition.contDiff (n := 1)).differentiable (by norm_num)

theorem smoothStep_deriv_nonneg (x : ℝ) : 0 ≤ deriv smoothTransition x :=
  smoothTransition.monotone.deriv_nonneg

/-! ### The pieces of the cup formula -/

/-- `u(t) = Real.smoothTransition (2t - 1/2)`. -/
def cu (t : ℝ) : ℝ := smoothTransition (2 * t - 1 / 2)

/-- `λ(t) = t (1 - u(t)) + (1 - t) u(t)`. -/
def cl (t : ℝ) : ℝ := t * (1 - cu t) + (1 - t) * cu t

/-- `r(s) = 1/2 + w(s)`. -/
def cr (s : ℝ) : ℝ := 1 / 2 + stdOffset s

/-- The cup formula on the whole plane: the smooth extension of the standard cup. -/
def cupExt (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - cr p.2 * cos (π * cu p.1), 0, 1 - cl p.1 - cr p.2 / 2 * sin (π * cu p.1))

theorem stdCupPoint_eq (p : I × I) : stdCupPoint p = cupExt ((p.1 : ℝ), (p.2 : ℝ)) := rfl

theorem cu_nonneg (t : ℝ) : 0 ≤ cu t := smoothTransition.nonneg _
theorem cu_le_one (t : ℝ) : cu t ≤ 1 := smoothTransition.le_one _

theorem cu_of_le {t : ℝ} (h : t ≤ 1 / 4) : cu t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem cu_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : cu t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem cu_one_sub (t : ℝ) : cu (1 - t) = 1 - cu t := by
  unfold cu
  rw [← smoothStep_one_sub]; congr 1; ring

theorem cu_lt_half {t : ℝ} (h : t < 1 / 2) : cu t < 1 / 2 := smoothStep_lt_half (by linarith)

theorem half_lt_cu {t : ℝ} (h : 1 / 2 < t) : 1 / 2 < cu t :=
  Real.half_lt_smoothTransition (by linarith)

theorem cu_half : cu (1 / 2) = 1 / 2 := by
  unfold cu; norm_num [Real.smoothTransition_half]

theorem cu_mono : Monotone cu := fun _ _ h =>
  smoothTransition.monotone (by linarith)

theorem cu_eq_half_iff {t : ℝ} : cu t = 1 / 2 ↔ t = 1 / 2 := by
  unfold cu; rw [Real.smoothTransition_eq_half_iff]; constructor <;> intro h <;> linarith

/-- The derivative of `u`. -/
def cd (t : ℝ) : ℝ := 2 * deriv smoothTransition (2 * t - 1 / 2)

theorem cd_nonneg (t : ℝ) : 0 ≤ cd t := by
  unfold cd; have := smoothStep_deriv_nonneg (2 * t - 1 / 2); positivity

theorem cd_half : 0 < cd (1 / 2) := by
  unfold cd; have := smoothStep_deriv_half_pos; norm_num at this ⊢; linarith

theorem hasDerivAt_cu (t : ℝ) : HasDerivAt cu (cd t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const (1 / 2)
  have h2 : HasDerivAt smoothTransition (deriv smoothTransition (2 * t - 1 / 2)) (2 * t - 1 / 2) :=
    (smoothStep_differentiable _).hasDerivAt
  have := h2.comp t h1
  rw [show cd t = deriv smoothTransition (2 * t - 1 / 2) * 2 by unfold cd; ring]
  exact this

theorem hasDerivAt_cl (t : ℝ) : HasDerivAt cl ((1 - 2 * cu t) + (1 - 2 * t) * cd t) t := by
  have hu := hasDerivAt_cu t
  have h : HasDerivAt (fun t => t * (1 - cu t) + (1 - t) * cu t)
      (1 * (1 - cu t) + t * (-cd t) + ((-1) * cu t + (1 - t) * cd t)) t := by
    have a := (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub hu)
    have b := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul hu
    exact (a.add b).congr_deriv (by simp)
  exact h.congr_deriv (by ring)

theorem contDiff_cu {n : ℕ∞} : ContDiff ℝ n cu :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_cupExt : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cupExt := by
  have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cu := contDiff_cu
  unfold cupExt cl cr stdOffset
  fun_prop

theorem cl_one_sub (t : ℝ) : cl (1 - t) = cl t := by
  unfold cl; rw [cu_one_sub]; ring

theorem cupExt_one_sub (t s : ℝ) :
    cupExt (1 - t, s) = (1 - (cupExt (t, s)).1, 0, (cupExt (t, s)).2.2) := by
  simp only [cupExt, cl_one_sub, cu_one_sub]
  have e : π * (1 - cu t) = π - π * cu t := by ring
  rw [e, cos_pi_sub, sin_pi_sub]
  ext <;> simp; ring

/-! ### Bounds -/

theorem cu_le_half {t : ℝ} (h : t ≤ 1 / 2) : cu t ≤ 1 / 2 := by
  rcases h.lt_or_eq with h | h
  · exact (cu_lt_half h).le
  · rw [h, cu_half]

theorem half_le_cu {t : ℝ} (h : 1 / 2 ≤ t) : 1 / 2 ≤ cu t := by
  rcases h.lt_or_eq with h | h
  · exact (half_lt_cu h).le
  · rw [← h, cu_half]

theorem cl_bounds_left {t : ℝ} (h1 : t ≤ 1 / 2) : t ≤ cl t ∧ cl t ≤ 1 / 2 := by
  have hu0 := cu_nonneg t
  have hu := cu_le_half h1
  unfold cl
  constructor
  · nlinarith [mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - cu t)
      (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]

theorem cl_bounds_right {t : ℝ} (h1 : 1 / 2 ≤ t) : 1 - t ≤ cl t ∧ cl t ≤ 1 / 2 := by
  have := cl_bounds_left (t := 1 - t) (by linarith)
  rwa [cl_one_sub] at this

theorem cl_le_half (t : ℝ) : cl t ≤ 1 / 2 := by
  rcases le_total t (1 / 2) with h | h
  · exact (cl_bounds_left h).2
  · exact (cl_bounds_right h).2

theorem cl_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ cl t := by
  rcases le_total t (1 / 2) with h | h
  · linarith [(cl_bounds_left h).1]
  · linarith [(cl_bounds_right h).1]

theorem cl_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < cl t := by
  rcases le_total t (1 / 2) with h | h
  · linarith [(cl_bounds_left h).1]
  · linarith [(cl_bounds_right h).1]

theorem cl_ge_sixteenth {t : ℝ} (h0 : 1 / 16 ≤ t) (h1 : t ≤ 15 / 16) : 1 / 16 ≤ cl t := by
  rcases le_total t (1 / 2) with h | h
  · linarith [(cl_bounds_left h).1]
  · linarith [(cl_bounds_right h).1]

theorem cl_lt_of_lt {t t' : ℝ} (htt : t < t') (h1 : t' ≤ 1 / 2) : cl t < cl t' := by
  have hu := cu_lt_half (show t < 1 / 2 by linarith)
  have hm : cu t ≤ cu t' := cu_mono htt.le
  unfold cl
  nlinarith [mul_pos (sub_pos.2 htt) (by linarith : (0 : ℝ) < 1 - 2 * cu t),
    mul_nonneg (sub_nonneg.2 hm) (by linarith : (0 : ℝ) ≤ 1 - 2 * t')]

theorem cr_bounds {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 1 / 4 ≤ cr s ∧ cr s ≤ 3 / 4 := by
  unfold cr stdOffset; constructor <;> linarith

theorem cr_pos {s : ℝ} (h0 : 0 ≤ s) : 0 < cr s := by
  unfold cr stdOffset; linarith

theorem angle_nonneg (t : ℝ) : 0 ≤ π * cu t := mul_nonneg pi_pos.le (cu_nonneg t)

theorem angle_le_pi (t : ℝ) : π * cu t ≤ π := by
  nlinarith [pi_pos, cu_le_one t]

theorem sin_angle_nonneg (t : ℝ) : 0 ≤ sin (π * cu t) :=
  sin_nonneg_of_nonneg_of_le_pi (angle_nonneg t) (angle_le_pi t)

theorem cos_angle_pos {t : ℝ} (h : t < 1 / 2) : 0 < cos (π * cu t) := by
  have hu := cu_lt_half h
  apply cos_pos_of_mem_Ioo
  constructor
  · nlinarith [pi_pos, angle_nonneg t]
  · nlinarith [pi_pos]

theorem cos_angle_nonneg {t : ℝ} (h : t ≤ 1 / 2) : 0 ≤ cos (π * cu t) := by
  rcases h.lt_or_eq with h | h
  · exact (cos_angle_pos h).le
  · rw [h, cu_half, mul_one_div, cos_pi_div_two]

theorem cos_angle_neg {t : ℝ} (h : 1 / 2 < t) : cos (π * cu t) < 0 := by
  have hu := half_lt_cu h
  apply cos_neg_of_pi_div_two_lt_of_lt
  · nlinarith [pi_pos]
  · nlinarith [pi_pos, angle_le_pi t]

theorem cos_angle_half : cos (π * cu (1 / 2)) = 0 := by
  rw [cu_half, mul_one_div, cos_pi_div_two]

/-! ### Values of the cup formula -/

theorem cupExt_left {t : ℝ} (s : ℝ) (h : t ≤ 1 / 4) : cupExt (t, s) = (-stdOffset s, 0, 1 - t) := by
  simp only [cupExt, cl, cr, cu_of_le h]
  ext <;> simp

theorem cupExt_right {t : ℝ} (s : ℝ) (h : 3 / 4 ≤ t) : cupExt (t, s) = (1 + stdOffset s, 0, t) := by
  simp only [cupExt, cl, cr, cu_of_ge h]
  ext <;> (simp; try ring)

theorem cupExt_height_ge {t s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 1 / 8 ≤ (cupExt (t, s)).2.2 := by
  have := cl_le_half t
  have hr := cr_bounds hs0 hs1
  have h1 := sin_le_one (π * cu t)
  have h0 := sin_angle_nonneg t
  simp only [cupExt]
  nlinarith [mul_le_mul hr.2 h1 h0 (by norm_num)]

theorem cupExt_height_le_one {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) :
    (cupExt (t, s)).2.2 ≤ 1 := by
  have := cl_nonneg ht0 ht1
  have := mul_nonneg (cr_pos hs0).le (sin_angle_nonneg t)
  simp only [cupExt]; nlinarith

theorem cupExt_height_lt_one {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 ≤ s) :
    (cupExt (t, s)).2.2 < 1 := by
  have := cl_pos ht0 ht1
  have := mul_nonneg (cr_pos hs0).le (sin_angle_nonneg t)
  simp only [cupExt]; nlinarith

theorem cupExt_height_mid {t s : ℝ} (ht0 : 1 / 16 ≤ t) (ht1 : t ≤ 15 / 16) (hs0 : 0 ≤ s) :
    (cupExt (t, s)).2.2 ≤ 15 / 16 := by
  have := cl_ge_sixteenth ht0 ht1
  have := mul_nonneg (cr_pos hs0).le (sin_angle_nonneg t)
  simp only [cupExt]; nlinarith

/-! ### Injectivity -/

theorem cup_not_lt {t t' r r' : ℝ} (ht' : t' ≤ 1 / 2) (hr : 0 < r) (htt : t < t')
    (hx : r * cos (π * cu t) = r' * cos (π * cu t'))
    (hz : cl t + r / 2 * sin (π * cu t) = cl t' + r' / 2 * sin (π * cu t')) : False := by
  have hc := cos_angle_pos (show t < 1 / 2 by linarith)
  have hc' := cos_angle_nonneg ht'
  have hcl := cl_lt_of_lt htt ht'
  have hu : cu t ≤ cu t' := cu_mono htt.le
  have hu' : cu t' ≤ 1 / 2 := cu_le_half ht'
  have hα : π * cu t ≤ π * cu t' := mul_le_mul_of_nonneg_left hu pi_pos.le
  have hcos : cos (π * cu t') ≤ cos (π * cu t) :=
    cos_le_cos_of_nonneg_of_le_pi (angle_nonneg t) (angle_le_pi t') hα
  have hsin : sin (π * cu t) ≤ sin (π * cu t') :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [angle_nonneg t, pi_pos])
      (by nlinarith [pi_pos]) hα
  have hs0 := sin_angle_nonneg t
  -- `cos α' > 0`, since otherwise `r cos α = 0`
  have hc'pos : 0 < cos (π * cu t') := by
    rcases hc'.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hx
      exact absurd hx (mul_pos hr hc).ne'
  -- `r ≤ r'`
  have hrr : r ≤ r' := by
    by_contra hlt
    push Not at hlt
    have : r' * cos (π * cu t') < r * cos (π * cu t') := mul_lt_mul_of_pos_right hlt hc'pos
    nlinarith [mul_le_mul_of_nonneg_left hcos hr.le]
  have : r * sin (π * cu t) ≤ r' * sin (π * cu t') :=
    mul_le_mul hrr hsin hs0 (by linarith)
  linarith

theorem cup_inj_left {t t' r r' : ℝ} (h1 : t ≤ 1 / 2) (h1' : t' ≤ 1 / 2)
    (hr : 0 < r) (hr' : 0 < r')
    (hx : r * cos (π * cu t) = r' * cos (π * cu t'))
    (hz : cl t + r / 2 * sin (π * cu t) = cl t' + r' / 2 * sin (π * cu t')) :
    t = t' ∧ r = r' := by
  have htt : t = t' := by
    rcases lt_trichotomy t t' with h | h | h
    · exact (cup_not_lt h1' hr h hx hz).elim
    · exact h
    · exact (cup_not_lt h1 hr' h hx.symm hz.symm).elim
  subst htt
  refine ⟨rfl, ?_⟩
  linear_combination cos (π * cu t) * hx + 2 * sin (π * cu t) * hz -
    (r - r') * sin_sq_add_cos_sq (π * cu t)

theorem cupExt_inj {t t' s s' : ℝ} (hs0 : 0 ≤ s) (hs0' : 0 ≤ s')
    (h : cupExt (t, s) = cupExt (t', s')) : t = t' ∧ s = s' := by
  have hx : cr s * cos (π * cu t) = cr s' * cos (π * cu t') := by
    have := congrArg Prod.fst h; simp only [cupExt] at this; linarith
  have hz : cl t + cr s / 2 * sin (π * cu t) = cl t' + cr s' / 2 * sin (π * cu t') := by
    have := congrArg (fun q => q.2.2) h; simp only [cupExt] at this; linarith
  have hr := cr_pos hs0
  have hr' := cr_pos hs0'
  have hcr : ∀ {a b : ℝ}, cr a = cr b → a = b := by
    intro a b hab; unfold cr stdOffset at hab; linarith
  rcases le_or_gt t (1 / 2) with ht | ht
  · rcases le_or_gt t' (1 / 2) with ht' | ht'
    · obtain ⟨h1, h2⟩ := cup_inj_left ht ht' hr hr' hx hz
      exact ⟨h1, hcr h2⟩
    · have := mul_nonneg hr.le (cos_angle_nonneg ht)
      have := mul_neg_of_pos_of_neg hr' (cos_angle_neg ht')
      linarith
  · rcases le_or_gt t' (1 / 2) with ht' | ht'
    · have := mul_nonneg hr'.le (cos_angle_nonneg ht')
      have := mul_neg_of_pos_of_neg hr (cos_angle_neg ht)
      linarith
    · have e : ∀ τ : ℝ, π * cu (1 - τ) = π - π * cu τ := fun τ => by rw [cu_one_sub]; ring
      have hx2 : cr s * cos (π * cu (1 - t)) = cr s' * cos (π * cu (1 - t')) := by
        rw [e, e, cos_pi_sub, cos_pi_sub]; linarith
      have hz2 : cl (1 - t) + cr s / 2 * sin (π * cu (1 - t)) =
          cl (1 - t') + cr s' / 2 * sin (π * cu (1 - t')) := by
        rw [e, e, sin_pi_sub, sin_pi_sub, cl_one_sub, cl_one_sub]; exact hz
      obtain ⟨h1, h2⟩ := cup_inj_left (by linarith) (by linarith) hr hr' hx2 hz2
      exact ⟨by linarith, hcr h2⟩

/-! ### The derivative -/

theorem hasDerivAt_cupExt_t (t s : ℝ) :
    HasDerivAt (fun τ => cupExt (τ, s))
      (cr s * (sin (π * cu t) * (π * cd t)), 0,
        -((1 - 2 * cu t) + (1 - 2 * t) * cd t) - cr s / 2 * (cos (π * cu t) * (π * cd t))) t := by
  have h1 := ((((hasDerivAt_cu t).const_mul π).cos).const_mul (cr s)).const_sub (1 / 2)
  have h3 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_cl t)).sub
    ((((hasDerivAt_cu t).const_mul π).sin).const_mul (cr s / 2))
  have key : HasDerivAt (fun τ => cupExt (τ, s))
      (-(cr s * (-sin (π * cu t) * (π * cd t))), (0 : ℝ),
        0 - (1 - 2 * cu t + (1 - 2 * t) * cd t) - cr s / 2 * (cos (π * cu t) * (π * cd t))) t :=
    h1.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h3)
  exact key.congr_deriv (by ext <;> simp only <;> ring)

theorem hasDerivAt_cupExt_s (t s : ℝ) :
    HasDerivAt (fun v => cupExt (t, v))
      (-(1 / 2) * cos (π * cu t), 0, -(1 / 4) * sin (π * cu t)) s := by
  have hr : HasDerivAt cr (1 / 2) s := by
    have := ((hasDerivAt_id s).sub_const (1 / 2)).div_const 2 |>.const_add (1 / 2)
    exact this.congr_deriv (by simp)
  have h1 := (hr.mul_const (cos (π * cu t))).const_sub (1 / 2)
  have h3 := (hasDerivAt_const s (1 - cl t)).sub ((hr.div_const 2).mul_const (sin (π * cu t)))
  have key : HasDerivAt (fun v => cupExt (t, v))
      (-(1 / 2 * cos (π * cu t)), (0 : ℝ), 0 - 1 / 2 / 2 * sin (π * cu t)) s :=
    h1.prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk h3)
  exact key.congr_deriv (by ext <;> simp only <;> ring)

theorem cup_det_pos {t s : ℝ} (hs0 : 0 ≤ s) :
    0 < cr s * π * cd t + 2 * ((1 - 2 * cu t) + (1 - 2 * t) * cd t) * cos (π * cu t) := by
  have hr := cr_pos hs0
  have hd := cd_nonneg t
  have h0 : 0 ≤ cr s * π * cd t := by have := pi_pos; positivity
  rcases lt_trichotomy t (1 / 2) with h | h | h
  · have hu := cu_lt_half h
    have hc := cos_angle_pos h
    have : 0 < (1 - 2 * cu t) + (1 - 2 * t) * cd t := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * t) hd]
    nlinarith [mul_pos this hc]
  · subst h
    rw [cos_angle_half]
    have := cd_half
    have := pi_pos
    simp only [mul_zero, add_zero]
    positivity
  · have hu := half_lt_cu h
    have hc := cos_angle_neg h
    have : (1 - 2 * cu t) + (1 - 2 * t) * cd t < 0 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * t - 1) hd]
    nlinarith [mul_pos_of_neg_of_neg this hc]

theorem fderiv_cupExt_injective {t s : ℝ} (hs0 : 0 ≤ s) :
    Function.Injective (fderiv ℝ cupExt (t, s)) := by
  have hd : DifferentiableAt ℝ cupExt (t, s) :=
    (contDiff_cupExt.differentiable (by simp)) _
  set L := fderiv ℝ cupExt (t, s) with hL
  have hT : L (1, 0) = (cr s * (sin (π * cu t) * (π * cd t)), 0,
        -((1 - 2 * cu t) + (1 - 2 * t) * cd t) - cr s / 2 * (cos (π * cu t) * (π * cd t))) := by
    have hline : HasDerivAt (fun τ : ℝ => (τ, s)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
    have h := hd.hasFDerivAt.comp_hasDerivAt t hline
    exact h.unique (hasDerivAt_cupExt_t t s)
  have hS : L (0, 1) = (-(1 / 2) * cos (π * cu t), 0, -(1 / 4) * sin (π * cu t)) := by
    have hline : HasDerivAt (fun v : ℝ => (t, v)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    have h := hd.hasFDerivAt.comp_hasDerivAt s hline
    exact h.unique (hasDerivAt_cupExt_s t s)
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  have hsplit : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, hT, hS] at hab
  have e1 := congrArg Prod.fst hab
  have e3 := congrArg (fun q => q.2.2) hab
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at e1 e3
  have hK := cup_det_pos (t := t) hs0
  have hss := sin_sq_add_cos_sq (π * cu t)
  set K := cr s * π * cd t + 2 * ((1 - 2 * cu t) + (1 - 2 * t) * cd t) * cos (π * cu t)
  have ha : a * K = 0 := by
    linear_combination (-4 * (-(1 / 4) * sin (π * cu t))) * e1 -
      (-4 * (-(1 / 2) * cos (π * cu t))) * e3 + (-(a * cr s * π * cd t)) * hss
  have hb : b * K = 0 := by
    linear_combination (4 * (-((1 - 2 * cu t) + (1 - 2 * t) * cd t) -
        cr s / 2 * (cos (π * cu t) * (π * cd t)))) * e1 -
      (4 * (cr s * (sin (π * cu t) * (π * cd t)))) * e3 + (-(b * cr s * π * cd t)) * hss
  have ha0 : a = 0 := by
    rcases mul_eq_zero.1 ha with h | h
    · exact h
    · exact absurd h hK.ne'
  have hb0 : b = 0 := by
    rcases mul_eq_zero.1 hb with h | h
    · exact h
    · exact absurd h hK.ne'
  simp [ha0, hb0]

/-! ### (a) The standard cup is a ribbon tangle -/

theorem continuous_of_fin_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Fin 0 × X → Y) : Continuous f :=
  ⟨fun U _ => by convert isOpen_empty; ext q; exact q.1.elim0⟩

/-- The parametrisation of the standard cup: one band, `stdCupPoint`, and no annulus. -/
def cupFun : C((Fin 1 × I × I) ⊕ (Fin 0 × Circle × I), ℝ × ℝ × ℝ) :=
  ⟨Sum.elim (fun q => stdCupPoint q.2) (fun q => q.1.elim0), by
    refine Continuous.sumElim ?_ (continuous_of_fin_zero _)
    show Continuous fun q : Fin 1 × I × I => cupExt ((q.2.1 : ℝ), (q.2.2 : ℝ))
    exact contDiff_cupExt.continuous.comp (by fun_prop)⟩

theorem cupFun_injective : Function.Injective cupFun := by
  rintro (⟨b, t, s⟩ | ⟨j, _, _⟩) (⟨b', t', s'⟩ | ⟨j', _, _⟩) h
  · have h' : cupExt ((t : ℝ), (s : ℝ)) = cupExt ((t' : ℝ), (s' : ℝ)) := h
    obtain ⟨h1, h2⟩ := cupExt_inj s.2.1 s'.2.1 h'
    rw [Subsingleton.elim b b', Subtype.ext h1, Subtype.ext h2]
  · exact j'.elim0
  · exact j.elim0
  · exact j.elim0

/-- The ends of the standard cup: `t = 0` at slot `0`, `t = 1` at slot `1`, both on top. -/
def cupSlot : Fin 1 × Bool ≃ Fin 0 ⊕ Fin 2 where
  toFun p := .inr (if p.2 then 1 else 0)
  invFun x := (0, Sum.elim (fun k => k.elim0) (fun k => decide (k = 1)) x)
  left_inv := by decide
  right_inv := by decide

theorem abs_sub_zero_of_mem (t : I) : |(t : ℝ) - 0| = t := by
  rw [sub_zero, abs_of_nonneg t.2.1]

theorem abs_sub_one_of_mem (t : I) : |(t : ℝ) - 1| = 1 - t := by
  rw [abs_of_nonpos (by linarith [t.2.2]), neg_sub]

/-- **The standard cup**, a ribbon tangle with source `[]`, target `[(a, false), (a, true)]`. -/
def stdCupTangle {Lab : Type*} (a : Lab) : RibbonTangle Lab where
  source := []
  target := [(a, false), (a, true)]
  bands := 1
  annuli := 0
  toFun := cupFun
  isEmbedding := (cupFun.continuous.isClosedEmbedding cupFun_injective).isEmbedding
  smooth_band _ := ⟨cupExt, contDiff_cupExt, fun _ _ => rfl,
    fun _ s => fderiv_cupExt_injective s.2.1⟩
  smooth_annulus j := j.elim0
  label _ := a
  slot := cupSlot
  slot_spec b e := by
    fin_cases b
    cases e
    · refine ⟨rfl, fun s => ?_⟩
      show cupExt (((0 : I) : ℝ), (s : ℝ)) = _
      rw [Set.Icc.coe_zero, cupExt_left _ (by norm_num)]
      simp [ribbonEnd, stdOffset]; ring
    · refine ⟨rfl, fun s => ?_⟩
      show cupExt (((1 : I) : ℝ), (s : ℝ)) = _
      rw [Set.Icc.coe_one, cupExt_right _ (by norm_num)]
      simp [ribbonEnd, stdOffset]
  mem_Icc := by
    rintro (⟨b, t, s⟩ | ⟨j, _, _⟩)
    · show (cupExt ((t : ℝ), (s : ℝ))).2.2 ∈ Icc 0 1
      exact ⟨by linarith [cupExt_height_ge (t := t) s.2.1 s.2.2],
        cupExt_height_le_one t.2.1 t.2.2 s.2.1⟩
    · exact j.elim0
  mem_Ioo := by
    rintro (⟨b, t, s⟩ | ⟨j, _, _⟩)
    · by_cases h0 : (t : ℝ) = 0
      · have : t = 0 := Subtype.ext (by simp [h0])
        exact Or.inr ⟨b, false, s, by simp [this]⟩
      by_cases h1 : (t : ℝ) = 1
      · have : t = 1 := Subtype.ext (by simp [h1])
        exact Or.inr ⟨b, true, s, by simp [this]⟩
      show (cupExt ((t : ℝ), (s : ℝ))).2.2 ∈ Ioo 0 1 ∨ _
      refine Or.inl ⟨by linarith [cupExt_height_ge (t := t) s.2.1 s.2.2], ?_⟩
      exact cupExt_height_lt_one (lt_of_le_of_ne t.2.1 (Ne.symm h0))
        (lt_of_le_of_ne t.2.2 h1) s.2.1
    · exact j.elim0
  straight := by
    refine ⟨1 / 16, by norm_num, ?_, ?_⟩
    · intro b e t s ht
      fin_cases b
      cases e
      · simp only [Bool.false_eq_true, if_false] at ht ⊢
        rw [abs_sub_zero_of_mem] at ht ⊢
        show cupExt ((t : ℝ), (s : ℝ)) = _
        rw [cupExt_left _ (by linarith)]
        simp [ribbonEnd, stdOffset]; ring
      · simp only [if_true] at ht ⊢
        rw [abs_sub_one_of_mem] at ht ⊢
        show cupExt ((t : ℝ), (s : ℝ)) = _
        rw [cupExt_right _ (by linarith)]
        simp [ribbonEnd, stdOffset]
    · rintro (⟨b, t, s⟩ | ⟨j, _, _⟩) h
      · have hz : (cupFun (.inl (b, t, s))).2.2 = (cupExt ((t : ℝ), (s : ℝ))).2.2 := rfl
        rw [hz] at h
        have hge := cupExt_height_ge (t := t) s.2.1 s.2.2
        rcases h with h | h
        · exact absurd h (by linarith)
        by_cases h0 : (t : ℝ) < 1 / 16
        · refine ⟨b, false, t, s, ?_, rfl⟩
          simp only [Bool.false_eq_true, if_false]; rw [abs_sub_zero_of_mem]; exact h0
        by_cases h1 : 15 / 16 < (t : ℝ)
        · refine ⟨b, true, t, s, ?_, rfl⟩
          simp only [if_true]; rw [abs_sub_one_of_mem]; linarith
        have := cupExt_height_mid (t := t) (s := s) (by linarith) (by linarith) s.2.1
        linarith
      · exact j.elim0

/-- (a) The standard cup passes the test `IsStdCup`, with the ends `map_cup` names. -/
theorem stdCupTangle_spec {Lab : Type*} (a : Lab) :
    (stdCupTangle a).source = [] ∧ (stdCupTangle a).target = [(a, false), (a, true)] ∧
      (stdCupTangle a).IsStdCup :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- (a) For every `Lab` and `a : Lab` there is a ribbon tangle with source `[]`, target
`[(a, false), (a, true)]` that is a standard cup. -/
theorem exists_isStdCup {Lab : Type*} (a : Lab) :
    ∃ T : RibbonTangle Lab, T.source = [] ∧ T.target = [(a, false), (a, true)] ∧ T.IsStdCup :=
  ⟨stdCupTangle a, stdCupTangle_spec a⟩

/-! ### (a) The standard cap is a ribbon tangle -/

/-- The cap formula on the whole plane: `capExt p = (1, 0, 1) - cupExt ((1, 1) - p)`. -/
def capExt (p : ℝ × ℝ) : ℝ × ℝ × ℝ := ((1 : ℝ), (0 : ℝ), (1 : ℝ)) - cupExt (((1 : ℝ), (1 : ℝ)) - p)

theorem capExt_apply (t s : ℝ) :
    capExt (t, s) = (1 - (cupExt (1 - t, 1 - s)).1, 0, 1 - (cupExt (1 - t, 1 - s)).2.2) := by
  simp only [capExt, Prod.mk_sub_mk]
  ext <;> simp [cupExt]

theorem stdCapPoint_eq (p : I × I) : stdCapPoint p = capExt ((p.1 : ℝ), (p.2 : ℝ)) := by
  rw [capExt_apply]; rfl

theorem contDiff_capExt : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) capExt :=
  contDiff_const.sub (contDiff_cupExt.comp (contDiff_const.sub contDiff_id))

theorem fderiv_capExt_injective {t s : ℝ} (hs1 : s ≤ 1) :
    Function.Injective (fderiv ℝ capExt (t, s)) := by
  set q : ℝ × ℝ := ((1 : ℝ), (1 : ℝ)) - (t, s)
  have hq : 0 ≤ q.2 := by simp [q]; linarith
  have hd : DifferentiableAt ℝ cupExt q := (contDiff_cupExt.differentiable (by simp)) _
  have hin : HasFDerivAt (fun p : ℝ × ℝ => ((1 : ℝ), (1 : ℝ)) - p)
      (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) (t, s) := (hasFDerivAt_id (t, s)).const_sub _
  have h := (hd.hasFDerivAt.comp (t, s) hin).const_sub ((1 : ℝ), (0 : ℝ), (1 : ℝ))
  have he : fderiv ℝ capExt (t, s) =
      -((fderiv ℝ cupExt q).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) := h.fderiv
  intro v w hvw
  rw [he] at hvw
  simp only [neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_neg, neg_neg] at hvw
  exact fderiv_cupExt_injective hq hvw

/-- The parametrisation of the standard cap: one band, `stdCapPoint`, and no annulus. -/
def capFun : C((Fin 1 × I × I) ⊕ (Fin 0 × Circle × I), ℝ × ℝ × ℝ) :=
  ⟨Sum.elim (fun q => stdCapPoint q.2) (fun q => q.1.elim0), by
    refine Continuous.sumElim ?_ (continuous_of_fin_zero _)
    have : (fun q : Fin 1 × I × I => stdCapPoint q.2) =
        fun q => capExt ((q.2.1 : ℝ), (q.2.2 : ℝ)) := funext fun q => stdCapPoint_eq q.2
    rw [this]
    exact contDiff_capExt.continuous.comp (by fun_prop)⟩

theorem capFun_inl (b : Fin 1) (t s : I) :
    capFun (.inl (b, t, s)) = capExt ((t : ℝ), (s : ℝ)) := stdCapPoint_eq (t, s)

theorem capFun_injective : Function.Injective capFun := by
  rintro (⟨b, t, s⟩ | ⟨j, _, _⟩) (⟨b', t', s'⟩ | ⟨j', _, _⟩) h
  · rw [capFun_inl, capFun_inl, capExt_apply, capExt_apply] at h
    have h' : cupExt (1 - (t : ℝ), 1 - (s : ℝ)) = cupExt (1 - (t' : ℝ), 1 - (s' : ℝ)) := by
      have e1 := congrArg Prod.fst h
      have e3 := congrArg (fun q => q.2.2) h
      simp only at e1 e3
      have y1 : (cupExt (1 - (t : ℝ), 1 - (s : ℝ))).2.1 = 0 := rfl
      have y2 : (cupExt (1 - (t' : ℝ), 1 - (s' : ℝ))).2.1 = 0 := rfl
      ext
      · linarith
      · rw [y1, y2]
      · linarith
    obtain ⟨h1, h2⟩ := cupExt_inj (by linarith [s.2.2]) (by linarith [s'.2.2]) h'
    rw [Subsingleton.elim b b', Subtype.ext (show (t : ℝ) = t' by linarith),
      Subtype.ext (show (s : ℝ) = s' by linarith)]
  · exact j'.elim0
  · exact j.elim0
  · exact j.elim0

/-- The ends of the standard cap: `t = 0` at slot `0`, `t = 1` at slot `1`, both at the bottom. -/
def capSlot : Fin 1 × Bool ≃ Fin 2 ⊕ Fin 0 where
  toFun p := .inl (if p.2 then 1 else 0)
  invFun x := (0, Sum.elim (fun k => decide (k = 1)) (fun k => k.elim0) x)
  left_inv := by decide
  right_inv := by decide

theorem capExt_left {t : ℝ} (s : ℝ) (h : t ≤ 1 / 4) : capExt (t, s) = (stdOffset s, 0, t) := by
  rw [capExt_apply, cupExt_right _ (by linarith)]
  ext <;> (simp [stdOffset]; try ring)

theorem capExt_right {t : ℝ} (s : ℝ) (h : 3 / 4 ≤ t) :
    capExt (t, s) = (1 - stdOffset s, 0, 1 - t) := by
  rw [capExt_apply, cupExt_left _ (by linarith)]
  ext <;> (simp [stdOffset]; try ring)

/-- **The standard cap**, a ribbon tangle with source `[(a, true), (a, false)]`, target `[]`. -/
def stdCapTangle {Lab : Type*} (a : Lab) : RibbonTangle Lab where
  source := [(a, true), (a, false)]
  target := []
  bands := 1
  annuli := 0
  toFun := capFun
  isEmbedding := (capFun.continuous.isClosedEmbedding capFun_injective).isEmbedding
  smooth_band _ := ⟨capExt, contDiff_capExt, fun t s => (stdCapPoint_eq (t, s)).symm,
    fun _ s => fderiv_capExt_injective s.2.2⟩
  smooth_annulus j := j.elim0
  label _ := a
  slot := capSlot
  slot_spec b e := by
    fin_cases b
    cases e
    · refine ⟨rfl, fun s => ?_⟩
      show capFun (.inl (0, (0 : I), s)) = _
      rw [capFun_inl, Set.Icc.coe_zero, capExt_left _ (by norm_num)]
      simp [ribbonEnd, stdOffset]
    · refine ⟨rfl, fun s => ?_⟩
      show capFun (.inl (0, (1 : I), s)) = _
      rw [capFun_inl, Set.Icc.coe_one, capExt_right _ (by norm_num)]
      simp [ribbonEnd, stdOffset]; ring
  mem_Icc := by
    rintro (⟨b, t, s⟩ | ⟨j, _, _⟩)
    · rw [capFun_inl, capExt_apply]
      have := cupExt_height_ge (t := 1 - (t : ℝ)) (s := 1 - (s : ℝ)) (by linarith [s.2.2])
        (by linarith [s.2.1])
      have := cupExt_height_le_one (t := 1 - (t : ℝ)) (s := 1 - (s : ℝ)) (by linarith [t.2.2])
        (by linarith [t.2.1]) (by linarith [s.2.2])
      exact ⟨by simp only; linarith, by simp only; linarith⟩
    · exact j.elim0
  mem_Ioo := by
    rintro (⟨b, t, s⟩ | ⟨j, _, _⟩)
    · by_cases h0 : (t : ℝ) = 0
      · have : t = 0 := Subtype.ext (by simp [h0])
        exact Or.inr ⟨b, false, s, by simp [this]⟩
      by_cases h1 : (t : ℝ) = 1
      · have : t = 1 := Subtype.ext (by simp [h1])
        exact Or.inr ⟨b, true, s, by simp [this]⟩
      left
      rw [capFun_inl, capExt_apply]
      have := cupExt_height_ge (t := 1 - (t : ℝ)) (s := 1 - (s : ℝ)) (by linarith [s.2.2])
        (by linarith [s.2.1])
      have := cupExt_height_lt_one (t := 1 - (t : ℝ)) (s := 1 - (s : ℝ))
        (by linarith [lt_of_le_of_ne t.2.2 h1]) (by linarith [lt_of_le_of_ne t.2.1 (Ne.symm h0)])
        (by linarith [s.2.2])
      exact ⟨by simp only; linarith, by simp only; linarith⟩
    · exact j.elim0
  straight := by
    refine ⟨1 / 16, by norm_num, ?_, ?_⟩
    · intro b e t s ht
      fin_cases b
      cases e
      · simp only [Bool.false_eq_true, if_false] at ht ⊢
        rw [abs_sub_zero_of_mem] at ht ⊢
        show capFun (.inl (0, t, s)) = _
        rw [capFun_inl, capExt_left _ (by linarith)]
        simp [ribbonEnd, stdOffset]
      · simp only [if_true] at ht ⊢
        rw [abs_sub_one_of_mem] at ht ⊢
        show capFun (.inl (0, t, s)) = _
        rw [capFun_inl, capExt_right _ (by linarith)]
        simp [ribbonEnd, stdOffset]; ring
    · rintro (⟨b, t, s⟩ | ⟨j, _, _⟩) h
      · rw [capFun_inl, capExt_apply] at h
        simp only at h
        have hge := cupExt_height_ge (t := 1 - (t : ℝ)) (s := 1 - (s : ℝ)) (by linarith [s.2.2])
          (by linarith [s.2.1])
        rcases h with h | h
        · by_cases h0 : (t : ℝ) < 1 / 16
          · refine ⟨b, false, t, s, ?_, rfl⟩
            simp only [Bool.false_eq_true, if_false]; rw [abs_sub_zero_of_mem]; exact h0
          by_cases h1 : 15 / 16 < (t : ℝ)
          · refine ⟨b, true, t, s, ?_, rfl⟩
            simp only [if_true]; rw [abs_sub_one_of_mem]; linarith
          have := cupExt_height_mid (t := 1 - (t : ℝ)) (s := 1 - (s : ℝ)) (by linarith)
            (by linarith) (by linarith [s.2.2])
          linarith
        · exact absurd h (by linarith)
      · exact j.elim0

/-- (a) The standard cap passes the test `IsStdCap`, with the ends `map_cap` names. -/
theorem stdCapTangle_spec {Lab : Type*} (a : Lab) :
    (stdCapTangle a).source = [(a, true), (a, false)] ∧ (stdCapTangle a).target = [] ∧
      (stdCapTangle a).IsStdCap :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- (a) For every `Lab` and `a : Lab` there is a ribbon tangle with source
`[(a, true), (a, false)]`, target `[]` that is a standard cap. -/
theorem exists_isStdCap {Lab : Type*} (a : Lab) :
    ∃ T : RibbonTangle Lab, T.source = [(a, true), (a, false)] ∧ T.target = [] ∧ T.IsStdCap :=
  ⟨stdCapTangle a, stdCapTangle_spec a⟩

/-! ### (b) Non-instance: a standard cup is not a standard cap -/

theorem cupExt_half_height : (cupExt (1 / 2, 1 / 2)).2.2 = 1 / 4 := by
  have hl : cl (1 / 2) = 1 / 2 := by unfold cl; rw [cu_half]; norm_num
  simp only [cupExt, hl, cu_half, cr, stdOffset, mul_one_div, sin_pi_div_two]
  norm_num

/-- (b) No ribbon tangle is both a standard cup and a standard cap: at `(t, s) = (1/2, 1/2)` the
cup has height `1/4` and the cap has height `3/4`. -/
theorem not_isStdCup_and_isStdCap {Lab : Type*} (T : RibbonTangle Lab) :
    ¬ (T.IsStdCup ∧ T.IsStdCap) := by
  rintro ⟨⟨hb, _, hcup⟩, ⟨_, _, hcap⟩⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have e := (hcup b (h, h)).symm.trans (hcap b (h, h))
  have e3 := congrArg (fun q => q.2.2) e
  rw [stdCupPoint_eq, stdCapPoint_eq, capExt_apply] at e3
  simp only at e3
  have hh : (h : ℝ) = 1 / 2 := rfl
  rw [hh, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, cupExt_half_height] at e3
  norm_num at e3

/-! ### (c) Wrong versions captured -/

/-- Near the end `t = 0` the height of every band of every ribbon tangle is exactly `t` (a bottom
end) or exactly `1 - t` (a top end). -/
theorem band_height_near_zero {Lab : Type*} (T : RibbonTangle Lab) (b : Fin T.bands) :
    ∃ ε > 0, ∀ t s : I, (t : ℝ) < ε →
      (T.toFun (.inl (b, t, s))).2.2 = t ∨ (T.toFun (.inl (b, t, s))).2.2 = 1 - t := by
  obtain ⟨ε, hε, hstr, -⟩ := T.straight
  refine ⟨ε, hε, fun t s ht => ?_⟩
  have hlt : |(t : ℝ) - (if false = true then 1 else 0)| < ε := by
    simp only [Bool.false_eq_true, if_false]; rw [abs_sub_zero_of_mem]; exact ht
  have key := hstr b false t s hlt
  simp only [Bool.false_eq_true, if_false, abs_sub_zero_of_mem] at key
  rcases hk : T.slot (b, false) with k | k <;> rw [hk] at key <;> simp only at key
  · left; rw [key]; rfl
  · right; rw [key]; rfl

/-- With source `[]`, every end is on the top level: near `t = 0` the height is exactly `1 - t`. -/
theorem band_height_near_zero_of_source_nil {Lab : Type*} (T : RibbonTangle Lab)
    (hs : T.source = []) (b : Fin T.bands) :
    ∃ ε > 0, ∀ t s : I, (t : ℝ) < ε → (T.toFun (.inl (b, t, s))).2.2 = 1 - t := by
  obtain ⟨ε, hε, hstr, -⟩ := T.straight
  refine ⟨ε, hε, fun t s ht => ?_⟩
  have hlt : |(t : ℝ) - (if false = true then 1 else 0)| < ε := by
    simp only [Bool.false_eq_true, if_false]; rw [abs_sub_zero_of_mem]; exact ht
  have key := hstr b false t s hlt
  simp only [Bool.false_eq_true, if_false, abs_sub_zero_of_mem] at key
  rcases hk : T.slot (b, false) with k | k <;> rw [hk] at key <;> simp only at key
  · exact absurd k.2 (by simp [hs])
  · rw [key]; rfl

/-- (c)(ii), general form: a formula `F` whose height at arbitrarily small `t > 0` is neither
`t` nor `1 - t` is the band of no ribbon tangle; `straight` excludes it. -/
theorem no_band_of_height_ne {Lab : Type*} (T : RibbonTangle Lab) (b : Fin T.bands)
    (F : I × I → ℝ × ℝ × ℝ) (hF : ∀ p, T.toFun (.inl (b, p)) = F p)
    (hbad : ∀ ε > 0, ∃ t s : I, (t : ℝ) < ε ∧ (F (t, s)).2.2 ≠ t ∧ (F (t, s)).2.2 ≠ 1 - t) :
    False := by
  obtain ⟨ε, hε, h⟩ := band_height_near_zero T b
  obtain ⟨t, s, ht, h1, h2⟩ := hbad ε hε
  rw [← hF] at h1 h2
  rcases h t s ht with e | e
  · exact h1 e
  · exact h2 e

/-- (c)(ii), the form for the cup test: with source `[]` (as in `map_cup`), a formula whose height
at arbitrarily small `t > 0` is not `1 - t` is the band of no ribbon tangle. -/
theorem no_cup_band_of_height_ne {Lab : Type*} (T : RibbonTangle Lab) (hs : T.source = [])
    (b : Fin T.bands) (F : I × I → ℝ × ℝ × ℝ) (hF : ∀ p, T.toFun (.inl (b, p)) = F p)
    (hbad : ∀ ε > 0, ∃ t s : I, (t : ℝ) < ε ∧ (F (t, s)).2.2 ≠ 1 - t) : False := by
  obtain ⟨ε, hε, h⟩ := band_height_near_zero_of_source_nil T hs b
  obtain ⟨t, s, ht, h1⟩ := hbad ε hε
  rw [← hF] at h1
  exact h1 (h t s ht)

/-- A point of the unit interval below a given positive bound and below `1/16`. -/
theorem exists_small (ε : ℝ) (hε : 0 < ε) :
    ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < ε ∧ (t : ℝ) ≤ 1 / 16 :=
  ⟨⟨min (ε / 2) (1 / 16), by positivity, by
      have := min_le_right (ε / 2) (1 / 16); linarith⟩,
    by simp only; positivity,
    by simp only; have := min_le_left (ε / 2) (1 / 16); linarith,
    min_le_right _ _⟩

/-- The piecewise linear clamp `u ↦ max 0 (min 1 u)`, used by the clamp formulas below. -/
def stdClamp (u : ℝ) : ℝ := max 0 (min 1 u)

/-- The depth of the clamp formula of the cup, built from the piecewise linear clamp: a wrong
version (with `oldStdSide`, `oldStdCupPoint`, `IsOldStdCup`). -/
def oldStdDepth (d τ : ℝ) : ℝ := stdClamp (2 * τ) / 4 + stdClamp (2 * τ - 1) * (1 / 4 + d / 2)

/-- See `oldStdDepth`. -/
def oldStdSide (τ : ℝ) : ℝ := -1 + 2 * stdClamp ((τ - 1) / 2)

/-- See `oldStdDepth`. -/
def oldStdCupPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (1 / 2 + (1 / 2 + stdOffset p.2) * oldStdSide (4 * (p.1 : ℝ)), 0,
    1 - oldStdDepth (stdOffset p.2) (min (4 * (p.1 : ℝ)) (4 - 4 * (p.1 : ℝ))))

/-- See `oldStdDepth`. -/
def IsOldStdCup {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = oldStdCupPoint p

theorem oldStdCupPoint_height {t : I} (s : I) (h : (t : ℝ) ≤ 1 / 8) :
    (oldStdCupPoint (t, s)).2.2 = 1 - 2 * t := by
  have h0 := t.2.1
  have hm : min (4 * (t : ℝ)) (4 - 4 * (t : ℝ)) = 4 * t := min_eq_left (by linarith)
  simp only [oldStdCupPoint, oldStdDepth, hm, stdClamp]
  rw [min_eq_right (by linarith : 2 * (4 * (t : ℝ)) ≤ 1), max_eq_right (by linarith),
    min_eq_right (by linarith : 2 * (4 * (t : ℝ)) - 1 ≤ 1), max_eq_left (by linarith)]
  ring

/-- (c)(i) The clamp formula for the cup is met by no ribbon tangle: its
height near `t = 0` is `1 - 2t`, while `straight` asks for `t` or `1 - t`. -/
theorem not_isOldStdCup {Lab : Type*} (T : RibbonTangle Lab) : ¬ IsOldStdCup T := by
  rintro ⟨hb, _, hT⟩
  refine no_band_of_height_ne T ⟨0, by omega⟩ oldStdCupPoint (hT _) fun ε hε => ?_
  obtain ⟨t, h0, h1, h2⟩ := exists_small ε hε
  refine ⟨t, 0, h1, ?_, ?_⟩ <;> rw [oldStdCupPoint_height _ (by linarith)] <;> intro e <;> linarith

/-- A wrong smooth cup: the formula of `stdCupPoint` with `λ(t)` replaced by
`2t (1 - u(t)) + (1 - t) u(t)`, so smooth, with the same ends in space, but with height `1 - 2t`
near `t = 0`. -/
def wrongCupPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (1 / 2 - cr p.2 * cos (π * cu p.1), 0,
    1 - (2 * (p.1 : ℝ) * (1 - cu p.1) + (1 - (p.1 : ℝ)) * cu p.1) - cr p.2 / 2 * sin (π * cu p.1))

theorem wrongCupPoint_height {t : I} (s : I) (h : (t : ℝ) ≤ 1 / 4) :
    (wrongCupPoint (t, s)).2.2 = 1 - 2 * t := by
  simp only [wrongCupPoint, cu_of_le h]; simp

/-- (c)(ii) The wrong smooth cup, with height `1 - 2t` near `t = 0`, is the band of no ribbon
tangle (whatever its ends), and in particular passes no cup test with source `[]`. -/
theorem not_wrongCup {Lab : Type*} (T : RibbonTangle Lab) (b : Fin T.bands)
    (hT : ∀ p, T.toFun (.inl (b, p)) = wrongCupPoint p) : False := by
  refine no_band_of_height_ne T b wrongCupPoint hT fun ε hε => ?_
  obtain ⟨t, h0, h1, h2⟩ := exists_small ε hε
  refine ⟨t, 0, h1, ?_, ?_⟩ <;> rw [wrongCupPoint_height _ (by linarith)] <;> intro e <;> linarith

/-- (c)(ii) Through the cup form of the lemma: with source `[]`, the wrong smooth cup is excluded
because its height near `t = 0` is not `1 - t`. -/
theorem not_wrongCup_of_source_nil {Lab : Type*} (T : RibbonTangle Lab) (hs : T.source = [])
    (b : Fin T.bands) (hT : ∀ p, T.toFun (.inl (b, p)) = wrongCupPoint p) : False := by
  refine no_cup_band_of_height_ne T hs b wrongCupPoint hT fun ε hε => ?_
  obtain ⟨t, h0, h1, h2⟩ := exists_small ε hε
  refine ⟨t, 0, h1, ?_⟩
  rw [wrongCupPoint_height _ (by linarith)]; intro e; linarith

/-- The test `IsStdCup` is not excluded the way the clamp test is: the cup band itself has height
exactly `1 - t` near `t = 0`, so the general lemma does not exclude it. -/
theorem stdCupPoint_height_near_zero {t : I} (s : I) (h : (t : ℝ) ≤ 1 / 4) :
    (stdCupPoint (t, s)).2.2 = 1 - t := by
  rw [stdCupPoint_eq, cupExt_left _ h]

/-! ### (c)(i) The clamp formula for the cap -/

/-- The clamp formula of the cap, built from `oldStdDepth` and `oldStdSide`: a wrong version. -/
def oldStdCapPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (1 / 2 - (1 / 2 + stdOffset (σ p.2 : ℝ)) * oldStdSide (4 * (σ p.1 : ℝ)), 0,
    oldStdDepth (stdOffset (σ p.2 : ℝ)) (min (4 * (σ p.1 : ℝ)) (4 - 4 * (σ p.1 : ℝ))))

/-- The cap test with the clamp formula `oldStdCapPoint`. -/
def IsOldStdCap {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = oldStdCapPoint p

theorem oldStdCapPoint_height {t : I} (s : I) (h : (t : ℝ) ≤ 1 / 8) :
    (oldStdCapPoint (t, s)).2.2 = 2 * t := by
  have h0 := t.2.1
  have hm : min (4 * (1 - (t : ℝ))) (4 - 4 * (1 - (t : ℝ))) = 4 * t := by
    rw [min_eq_right (by linarith)]; ring
  simp only [oldStdCapPoint, oldStdDepth, unitInterval.coe_symm_eq, hm, stdClamp]
  rw [min_eq_right (by linarith : 2 * (4 * (t : ℝ)) ≤ 1), max_eq_right (by linarith),
    min_eq_right (by linarith : 2 * (4 * (t : ℝ)) - 1 ≤ 1), max_eq_left (by linarith)]
  ring

/-- (c)(i) The clamp formula for the cap is met by no ribbon tangle: its
height near `t = 0` is `2t`, while `straight` asks for `t` or `1 - t`. -/
theorem not_isOldStdCap {Lab : Type*} (T : RibbonTangle Lab) : ¬ IsOldStdCap T := by
  rintro ⟨hb, _, hT⟩
  refine no_band_of_height_ne T ⟨0, by omega⟩ oldStdCapPoint (hT _) fun ε hε => ?_
  obtain ⟨t, h0, h1, h2⟩ := exists_small ε hε
  refine ⟨t, 0, h1, ?_, ?_⟩ <;> rw [oldStdCapPoint_height _ (by linarith)] <;> intro e <;> linarith

/-! ### SIDE -/

/-- The cup band lies in the plane `y = 0`. -/
theorem stdCupPoint_planar (p : I × I) : (stdCupPoint p).2.1 = 0 := rfl

/-- The cap band lies in the plane `y = 0`. -/
theorem stdCapPoint_planar (p : I × I) : (stdCapPoint p).2.1 = 0 := rfl

theorem fderiv_cupExt_t (t s : ℝ) :
    fderiv ℝ cupExt (t, s) (1, 0) = (cr s * (sin (π * cu t) * (π * cd t)), 0,
      -((1 - 2 * cu t) + (1 - 2 * t) * cd t) - cr s / 2 * (cos (π * cu t) * (π * cd t))) := by
  have hd : DifferentiableAt ℝ cupExt (t, s) :=
    (contDiff_cupExt.differentiable (by simp)) _
  have hline : HasDerivAt (fun τ : ℝ => (τ, s)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have h := hd.hasFDerivAt.comp_hasDerivAt t hline
  exact h.unique (hasDerivAt_cupExt_t t s)

theorem fderiv_cupExt_s (t s : ℝ) :
    fderiv ℝ cupExt (t, s) (0, 1) = (-(1 / 2) * cos (π * cu t), 0, -(1 / 4) * sin (π * cu t)) := by
  have hd : DifferentiableAt ℝ cupExt (t, s) :=
    (contDiff_cupExt.differentiable (by simp)) _
  have hline : HasDerivAt (fun v : ℝ => (t, v)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  have h := hd.hasFDerivAt.comp_hasDerivAt s hline
  exact h.unique (hasDerivAt_cupExt_s t s)

/-- SIDE, cup. At every point `(t, s)` with `s ≥ 0` (so at every point of the band), the `y`
component of `∂p/∂t × ∂p/∂s` is positive: the preferred side of the cup is the front `y > 0`
all along the band (the two partial derivatives lie in the plane `y = 0`). -/
theorem cupExt_normal_y_pos {t s : ℝ} (hs0 : 0 ≤ s) :
    0 < (fderiv ℝ cupExt (t, s) (1, 0)).2.2 * (fderiv ℝ cupExt (t, s) (0, 1)).1 -
      (fderiv ℝ cupExt (t, s) (1, 0)).1 * (fderiv ℝ cupExt (t, s) (0, 1)).2.2 := by
  rw [fderiv_cupExt_t, fderiv_cupExt_s]
  simp only
  have hK := cup_det_pos (t := t) hs0
  have hss := sin_sq_add_cos_sq (π * cu t)
  have e : (-((1 - 2 * cu t) + (1 - 2 * t) * cd t) - cr s / 2 * (cos (π * cu t) * (π * cd t))) *
        (-(1 / 2) * cos (π * cu t)) -
      cr s * (sin (π * cu t) * (π * cd t)) * (-(1 / 4) * sin (π * cu t)) =
      (cr s * π * cd t + 2 * ((1 - 2 * cu t) + (1 - 2 * t) * cd t) * cos (π * cu t)) / 4 := by
    linear_combination (cr s * π * cd t / 4) * hss
  rw [e]
  linarith

theorem fderiv_capExt_apply (t s : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ capExt (t, s) v = fderiv ℝ cupExt (1 - t, 1 - s) v := by
  set q : ℝ × ℝ := ((1 : ℝ), (1 : ℝ)) - (t, s)
  have hq : q = (1 - t, 1 - s) := rfl
  have hd : DifferentiableAt ℝ cupExt q := (contDiff_cupExt.differentiable (by simp)) _
  have hin : HasFDerivAt (fun p : ℝ × ℝ => ((1 : ℝ), (1 : ℝ)) - p)
      (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) (t, s) := (hasFDerivAt_id (t, s)).const_sub _
  have h := (hd.hasFDerivAt.comp (t, s) hin).const_sub ((1 : ℝ), (0 : ℝ), (1 : ℝ))
  have he : fderiv ℝ capExt (t, s) =
      -((fderiv ℝ cupExt q).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) := h.fderiv
  rw [he, ← hq]
  simp

/-- SIDE, cap. At every point `(t, s)` with `s ≤ 1` (so at every point of the band), the `y`
component of `∂p/∂t × ∂p/∂s` is positive: the preferred side of the cap is the front `y > 0`
all along the band. -/
theorem capExt_normal_y_pos {t s : ℝ} (hs1 : s ≤ 1) :
    0 < (fderiv ℝ capExt (t, s) (1, 0)).2.2 * (fderiv ℝ capExt (t, s) (0, 1)).1 -
      (fderiv ℝ capExt (t, s) (1, 0)).1 * (fderiv ℝ capExt (t, s) (0, 1)).2.2 := by
  rw [fderiv_capExt_apply, fderiv_capExt_apply]
  exact cupExt_normal_y_pos (by linarith)

/-! ### The fields `map_cup` and `map_cap` apply -/

section Applies

open CategoryTheory MonoidalCategory Limits

universe w w₁ w₂ w₃

/-- The constructed standard cup carries exactly the ends that the field `map_cup` of
`RibbonTangleFunctor` names: the field applies to it. -/
theorem map_cup_applies {D : Type w} [Category.{w₂} D] [MonoidalCategory D]
    [RightRigidCategory D] [BraidedCategory D] [RibbonCategory D] [Preadditive D]
    [HasBinaryBiproducts D] {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C]
    {Tang : RibbonTangleCategory D C} (F : RibbonTangleFunctor Tang) (a : D) :
    F.toFunctor.map (Tang.toHom (stdCupTangle a)) =
      eqToHom (congrArg (F.toFunctor.obj ∘ Tang.obj) (stdCupTangle_spec a).1) ≫
        (F.toTangleFunctor.objIso []).hom ≫ η_ a aᘁ ≫ a ◁ (ρ_ aᘁ).inv ≫
        (F.toTangleFunctor.objIso [(a, false), (a, true)]).inv ≫
        eqToHom (congrArg (F.toFunctor.obj ∘ Tang.obj) (stdCupTangle_spec a).2.1.symm) :=
  F.map_cup _ a (stdCupTangle_spec a).1 (stdCupTangle_spec a).2.1 (stdCupTangle_spec a).2.2

/-- The constructed standard cap carries exactly the ends that the field `map_cap` of
`RibbonTangleFunctor` names: the field applies to it. -/
theorem map_cap_applies {D : Type w} [Category.{w₂} D] [MonoidalCategory D]
    [RightRigidCategory D] [BraidedCategory D] [RibbonCategory D] [Preadditive D]
    [HasBinaryBiproducts D] {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C]
    {Tang : RibbonTangleCategory D C} (F : RibbonTangleFunctor Tang) (a : D) :
    F.toFunctor.map (Tang.toHom (stdCapTangle a)) =
      eqToHom (congrArg (F.toFunctor.obj ∘ Tang.obj) (stdCapTangle_spec a).1) ≫
        (F.toTangleFunctor.objIso [(a, true), (a, false)]).hom ≫ aᘁ ◁ (ρ_ a).hom ≫ ε_ a aᘁ ≫
        (F.toTangleFunctor.objIso []).inv ≫
        eqToHom (congrArg (F.toFunctor.obj ∘ Tang.obj) (stdCapTangle_spec a).2.1.symm) :=
  F.map_cap _ a (stdCapTangle_spec a).1 (stdCapTangle_spec a).2.1 (stdCapTangle_spec a).2.2

end Applies

end RibbonTangle.CupCap
