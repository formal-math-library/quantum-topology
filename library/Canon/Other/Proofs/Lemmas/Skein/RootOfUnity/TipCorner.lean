import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipArcs
import Canon.Other.Proofs.Lemmas.Skein.Torus.Corner
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The corners of a smoothed crossing of a tip and a loop

In the coordinates `(X, Y)` along a loop and along a tip, counted from their crossing, the
smoothed tip runs up the tip, round one turn of the loop and on along the tip. It is parametrised
by `X + Y`, which increases along it, and its corners are those of the model of a smoothing in the
cube of half width `1 / 64`.

## Main definitions

* `Canon.Skein.ShellTip.phase`, `Canon.Skein.ShellTip.cornerY`: the smoothed path.
* `Canon.Skein.ShellTip.loopBump`: the height of the loop over the tip at the crossing.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.ShellTip

/-- The sum of the two coordinates along a smoothed tip. -/
def phase (t : ℝ) : ℝ := progress t - 1 / 2 + smoothTransition (t + 1 / 2)

/-- The difference of the coordinates near a corner of a smoothed tip. -/
def cornerGap (σ : ℝ) : ℝ := smoothingWidth (64 * σ) / 64

/-- The coordinate along the tip of the smoothed path with the sum `σ` of both coordinates. -/
def cornerY (σ : ℝ) : ℝ := (σ - cornerGap σ) / 2 + (σ - 1 + cornerGap (σ - 1)) / 2

/-- The height of the loop at the time `X` after the crossing. -/
def loopBump (X : ℝ) : ℝ := Torus.periodicBump (T := 16) (by norm_num) (16 * X)

/-! ### The middle of a tip -/

lemma progress_neg (t : ℝ) : progress (-t) = 1 - progress t := by
  have hd := smoothTransition.pos_denom ((t + 2) / 4)
  rw [progress, progress, smoothTransition, smoothTransition,
    show (1 : ℝ) - (-t + 2) / 4 = (t + 2) / 4 by ring,
    show (-t + 2) / 4 = 1 - (t + 2) / 4 by ring, add_comm (expNegInvGlue (1 - (t + 2) / 4)),
    one_sub_div hd.ne', add_sub_cancel_left]

lemma progress_neg_one_mem : progress (-1) ∈ Icc (1 / 32 : ℝ) (1 / 4) := by
  have h1 : expNegInvGlue (1 / 4) = exp (-4) := by norm_num [expNegInvGlue]
  have h2 : expNegInvGlue (1 - 1 / 4) = exp (-4) * exp (8 / 3) := by
    rw [← exp_add]; norm_num [expNegInvGlue]
  have hlo : 3 ≤ exp (8 / 3) := le_trans (by norm_num) (add_one_le_exp _)
  have hhi : exp (8 / 3) ≤ 27 := by
    calc exp (8 / 3) ≤ exp ((3 : ℕ) * 1) := exp_le_exp.2 (by norm_num)
      _ = exp 1 ^ 3 := exp_nat_mul 1 3
      _ ≤ 3 ^ 3 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 3
      _ = 27 := by norm_num
  have e : progress (-1) = 1 / (1 + exp (8 / 3)) := by
    rw [progress, show ((-1 : ℝ) + 2) / 4 = 1 / 4 by norm_num, smoothTransition, h1, h2]
    field_simp
  rw [e]
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Half of the part of a tip at the level zero, in the coordinate along the tip. -/
def reach : ℝ := progress 1 - 1 / 2

lemma progress_neg_one : progress (-1) = 1 / 2 - reach := by
  rw [progress_neg, reach]; ring

lemma progress_one : progress 1 = 1 / 2 + reach := by rw [reach]; ring

lemma reach_mem : reach ∈ Icc (1 / 4 : ℝ) (15 / 32) := by
  obtain ⟨h1, h2⟩ := progress_neg_one_mem
  rw [progress_neg_one] at h1 h2
  constructor <;> linarith

lemma progress_mono : Monotone progress :=
  smoothTransition.monotone.comp fun a b h => by linarith

lemma abs_progress_sub_half_le {t : ℝ} (h : |t| ≤ 1) : |progress t - 1 / 2| ≤ reach := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have a := progress_mono h1
  have b := progress_mono h2
  rw [progress_neg_one] at a
  rw [progress_one] at b
  rw [abs_le]
  constructor <;> linarith

lemma reach_le_abs_progress_sub_half {t : ℝ} (h : 1 ≤ |t|) : reach ≤ |progress t - 1 / 2| := by
  rcases le_abs.1 h with h1 | h1
  · have := progress_mono h1
    rw [progress_one] at this
    exact le_trans (by linarith) (le_abs_self _)
  · have := progress_mono (show t ≤ -1 by linarith)
    rw [progress_neg_one] at this
    exact le_trans (by linarith) (neg_le_abs _)

lemma exists_progress_eq {Y : ℝ} (h : |Y| ≤ reach) : ∃ t, |t| ≤ 1 ∧ progress t - 1 / 2 = Y := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    contDiff_progress.continuous.continuousOn (show Y + 1 / 2 ∈ Icc _ _ from
      ⟨by rw [progress_neg_one]; linarith, by rw [progress_one]; linarith⟩)
  exact ⟨t, abs_le.2 ht, by linarith⟩

/-! ### The phase -/

@[fun_prop]
lemma contDiff_phase : ContDiff ℝ ∞ phase :=
  (contDiff_progress.sub contDiff_const).add (smoothTransition.contDiff.comp (by fun_prop))

lemma phase_of_le {t : ℝ} (h : t ≤ -(1 / 2)) : phase t = progress t - 1 / 2 := by
  rw [phase, smoothTransition.zero_of_nonpos (by linarith), add_zero]

lemma phase_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : phase t = progress t + 1 / 2 := by
  rw [phase, smoothTransition.one_of_one_le (by linarith)]; ring

lemma phase_strictMonoOn : StrictMonoOn phase (Icc (-2) 2) := fun a ha b hb h => by
  have := progress_strictMonoOn ha hb h
  have := smoothTransition.monotone (show a + 1 / 2 ≤ b + 1 / 2 by linarith)
  simp only [phase]
  linarith

lemma deriv_phase_pos {t : ℝ} (h : |t| < 2) : 0 < deriv phase t := by
  have h1 : HasDerivAt (fun t : ℝ => smoothTransition (t + 1 / 2))
      (deriv smoothTransition (t + 1 / 2)) t :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      |>.comp_add_const _ _
  have hd : HasDerivAt phase (deriv progress t + deriv smoothTransition (t + 1 / 2)) t :=
    (((contDiff_progress.differentiable (by simp) t).hasDerivAt.sub_const _).add h1)
  rw [hd.deriv]
  exact add_pos_of_pos_of_nonneg (deriv_progress_pos h) smoothTransition.monotone.deriv_nonneg

lemma phase_mem {t : ℝ} (h : |t| ≤ 1) : phase t ∈ Icc (-reach) (1 + reach) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_progress_sub_half_le h)
  have := smoothTransition.nonneg (t + 1 / 2)
  have := smoothTransition.le_one (t + 1 / 2)
  simp only [phase]
  constructor <;> linarith

lemma exists_phase_eq {σ : ℝ} (h : σ ∈ Icc (-reach) (1 + reach)) :
    ∃ t, |t| ≤ 1 ∧ phase t = σ := by
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    contDiff_phase.continuous.continuousOn (show σ ∈ Icc _ _ from
      ⟨by rw [phase_of_le (by norm_num), progress_neg_one]; linarith [h.1],
        by rw [phase_of_ge (by norm_num), progress_one]; linarith [h.2]⟩)
  exact ⟨t, abs_le.2 ht, e⟩

/-! ### The corners -/

@[fun_prop]
lemma contDiff_cornerGap : ContDiff ℝ ∞ cornerGap :=
  (contDiff_smoothingWidth.comp (contDiff_const.mul contDiff_id)).div_const 64

@[fun_prop]
lemma contDiff_cornerY : ContDiff ℝ ∞ cornerY :=
  ((contDiff_id.sub contDiff_cornerGap).div_const 2).add
    ((((contDiff_id.sub contDiff_const)).add
      (contDiff_cornerGap.comp (contDiff_id.sub contDiff_const))).div_const 2)

lemma cornerGap_of_le_abs {σ : ℝ} (h : 1 / 128 ≤ |σ|) : cornerGap σ = |σ| := by
  rw [cornerGap, smoothingWidth_of_half_le_abs (by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 64 by norm_num)]; linarith), abs_mul,
    abs_of_pos (show (0 : ℝ) < 64 by norm_num)]
  ring

lemma abs_lt_cornerGap {σ : ℝ} (h : |σ| < 1 / 128) : |σ| < cornerGap σ := by
  have h' : |64 * σ| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 64 by norm_num)]; linarith
  have hb := bend_pos (s := (64 * σ) ^ 2) (by nlinarith [sq_abs (64 * σ), abs_nonneg (64 * σ)])
  have : |64 * σ| < smoothingWidth (64 * σ) :=
    abs_lt_of_sq_lt_sq (by rw [sq_smoothingWidth]; linarith) (smoothingWidth_pos _).le
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 64 by norm_num)] at this
  rw [cornerGap]
  linarith

lemma abs_le_cornerGap (σ : ℝ) : |σ| ≤ cornerGap σ := by
  rcases lt_or_ge |σ| (1 / 128) with h | h
  · exact (abs_lt_cornerGap h).le
  · exact (cornerGap_of_le_abs h).ge

lemma cornerGap_lt {σ : ℝ} (h : |σ| < 1 / 128) : cornerGap σ < 3 / 256 := by
  have h' : |64 * σ| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 64 by norm_num)]; linarith
  have : smoothingWidth (64 * σ) < 3 / 4 := by
    rw [smoothingWidth, Real.sqrt_lt' (by norm_num)]
    nlinarith [bend_le ((64 * σ) ^ 2), sq_abs (64 * σ), abs_nonneg (64 * σ)]
  rw [cornerGap]
  linarith

lemma cornerY_of_le_half {σ : ℝ} (h : σ ≤ 1 - 1 / 128) : cornerY σ = (σ - cornerGap σ) / 2 := by
  rw [cornerY, cornerGap_of_le_abs (σ := σ - 1) (by rw [abs_of_neg] <;> linarith),
    abs_of_neg (by linarith)]
  ring

lemma cornerY_of_half_le {σ : ℝ} (h : 1 / 128 ≤ σ) :
    cornerY σ = (σ - 1 + cornerGap (σ - 1)) / 2 := by
  rw [cornerY, cornerGap_of_le_abs (σ := σ) (by rw [abs_of_pos] <;> linarith),
    abs_of_pos (by linarith)]
  ring

lemma cornerY_of_le {σ : ℝ} (h : σ ≤ -(1 / 128)) : cornerY σ = σ := by
  rw [cornerY_of_le_half (by linarith), cornerGap_of_le_abs (by rw [abs_of_neg] <;> linarith),
    abs_of_neg (by linarith)]
  ring

lemma cornerY_of_middle {σ : ℝ} (h1 : 1 / 128 ≤ σ) (h2 : σ ≤ 1 - 1 / 128) : cornerY σ = 0 := by
  rw [cornerY_of_le_half h2, cornerGap_of_le_abs (by rw [abs_of_pos] <;> linarith),
    abs_of_pos (by linarith)]
  ring

lemma cornerY_of_ge {σ : ℝ} (h : 1 + 1 / 128 ≤ σ) : cornerY σ = σ - 1 := by
  rw [cornerY_of_half_le (by linarith), cornerGap_of_le_abs (by rw [abs_of_pos] <;> linarith),
    abs_of_pos (by linarith)]
  ring

lemma cornerY_nonpos {σ : ℝ} (h : σ ≤ 1 - 1 / 128) : cornerY σ ≤ 0 := by
  rw [cornerY_of_le_half h]
  linarith [(le_abs_self σ).trans (abs_le_cornerGap σ)]

lemma cornerY_nonneg {σ : ℝ} (h : 1 / 128 ≤ σ) : 0 ≤ cornerY σ := by
  rw [cornerY_of_half_le h]
  linarith [(neg_le_abs (σ - 1)).trans (abs_le_cornerGap (σ - 1))]

lemma cornerY_corner {σ : ℝ} (h : |σ| < 1 / 128) :
    cornerY σ ∈ Ioo (-(1 / 100) : ℝ) 0 ∧ σ - cornerY σ ∈ Ioo (0 : ℝ) (1 / 100) := by
  have h1 := abs_lt_cornerGap h
  have h2 := cornerGap_lt h
  have := le_abs_self σ
  have := neg_le_abs σ
  obtain ⟨h3, h4⟩ := abs_lt.1 h
  rw [cornerY_of_le_half (by linarith)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma cornerY_corner_one {σ : ℝ} (h : |σ - 1| < 1 / 128) :
    cornerY σ ∈ Ioo (0 : ℝ) (1 / 100) ∧ σ - cornerY σ - 1 ∈ Ioo (-(1 / 100) : ℝ) 0 := by
  have h1 := abs_lt_cornerGap h
  have h2 := cornerGap_lt h
  have := le_abs_self (σ - 1)
  have := neg_le_abs (σ - 1)
  obtain ⟨h3, h4⟩ := abs_lt.1 h
  rw [cornerY_of_half_le (by linarith)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The five parts of the smoothed path. -/
lemma cornerY_cases (σ : ℝ) :
    (σ ≤ -(1 / 128) ∧ cornerY σ = σ) ∨ |σ| < 1 / 128 ∨
      (σ ∈ Icc (1 / 128) (1 - 1 / 128) ∧ cornerY σ = 0) ∨ |σ - 1| < 1 / 128 ∨
      (1 + 1 / 128 ≤ σ ∧ cornerY σ = σ - 1) := by
  by_cases h1 : σ ≤ -(1 / 128)
  · exact .inl ⟨h1, cornerY_of_le h1⟩
  by_cases h2 : σ < 1 / 128
  · exact .inr (.inl (abs_lt.2 ⟨by linarith, h2⟩))
  by_cases h3 : σ ≤ 1 - 1 / 128
  · exact .inr (.inr (.inl ⟨⟨by linarith, h3⟩, cornerY_of_middle (by linarith) h3⟩))
  by_cases h4 : σ < 1 + 1 / 128
  · exact .inr (.inr (.inr (.inl (abs_lt.2 ⟨by linarith, by linarith⟩))))
  · exact .inr (.inr (.inr (.inr ⟨by linarith, cornerY_of_ge (by linarith)⟩)))

lemma sub_cornerY_mem (σ : ℝ) :
    σ - cornerY σ ∈ Ioo (-(1 / 100) : ℝ) (1 + 1 / 100) := by
  rcases cornerY_cases σ with ⟨-, e⟩ | h | ⟨⟨h1, h2⟩, e⟩ | h | ⟨-, e⟩
  · rw [e, sub_self]; norm_num
  · obtain ⟨-, h1, h2⟩ := cornerY_corner h; constructor <;> linarith
  · rw [e]; constructor <;> linarith
  · obtain ⟨-, h1, h2⟩ := cornerY_corner_one h; constructor <;> linarith
  · rw [e]; norm_num

lemma abs_cornerY_le {t : ℝ} (h : |t| ≤ 1) : |cornerY (phase t)| ≤ reach := by
  obtain ⟨h1, h2⟩ := phase_mem h
  obtain ⟨h3, h4⟩ := reach_mem
  rcases cornerY_cases (phase t) with ⟨h', e⟩ | h' | ⟨-, e⟩ | h' | ⟨h', e⟩
  · rw [e, abs_of_nonpos (by linarith)]; linarith
  · obtain ⟨⟨a, b⟩, -⟩ := cornerY_corner h'; rw [abs_le]; constructor <;> linarith
  · rw [e, abs_zero]; linarith
  · obtain ⟨⟨a, b⟩, -⟩ := cornerY_corner_one h'; rw [abs_le]; constructor <;> linarith
  · rw [e, abs_of_nonneg (by linarith)]; linarith

lemma cornerY_phase_of_le {t : ℝ} (h : t ≤ -1) :
    cornerY (phase t) = progress t - 1 / 2 ∧ phase t - cornerY (phase t) = 0 := by
  have hp := progress_mono h
  rw [progress_neg_one] at hp
  rw [phase_of_le (by linarith), cornerY_of_le (by linarith [reach_mem.1])]
  simp

lemma cornerY_phase_of_ge {t : ℝ} (h : 1 ≤ t) :
    cornerY (phase t) = progress t - 1 / 2 ∧ phase t - cornerY (phase t) = 1 := by
  have hp := progress_mono h
  rw [progress_one] at hp
  rw [phase_of_ge (by linarith), cornerY_of_ge (by linarith [reach_mem.1])]
  constructor <;> ring

/-- Two times of the middle of the smoothed path where, after a straightening by `r`, the
coordinates along the tip agree and those along the loop differ by a whole turn are equal. -/
lemma straight_injective {r s t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hY : (1 - r) * cornerY (phase s) + r * (progress s - 1 / 2) =
      (1 - r) * cornerY (phase t) + r * (progress t - 1 / 2))
    (hX : ∃ m : ℤ, (1 - r) * (phase s - cornerY (phase s)) + r * progress s =
      (1 - r) * (phase t - cornerY (phase t)) + r * progress t + m) : s = t := by
  have hmem : ∀ {a}, |a| ≤ 1 → a ∈ Icc (-2 : ℝ) 2 := fun {a} h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h; constructor <;> linarith
  wlog hle : s ≤ t generalizing s t
  · obtain ⟨m, hm⟩ := hX
    exact (this ht hs hY.symm ⟨-m, by push_cast; linarith⟩ (le_of_not_ge hle)).symm
  rcases hle.eq_or_lt with h | hlt
  · exact h
  exfalso
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨m, hm⟩ := hX
  have hp := progress_strictMonoOn (hmem hs) (hmem ht) hlt
  have hσ := phase_strictMonoOn (hmem hs) (hmem ht) hlt
  obtain ⟨hs1, hs2⟩ := phase_mem hs
  obtain ⟨ht1, ht2⟩ := phase_mem ht
  obtain ⟨ha1, ha2⟩ := reach_mem
  obtain ⟨ps1, ps2⟩ := abs_le.1 (abs_progress_sub_half_le hs)
  obtain ⟨pt1, pt2⟩ := abs_le.1 (abs_progress_sub_half_le ht)
  set σ := phase s with hσdef
  set σ' := phase t with hσ'def
  -- the sum of the two coordinates grows, but by less than one turn
  have hsum : (1 - r) * (σ' - σ) + 2 * r * (progress t - progress s) = -m := by linarith
  suffices hb : σ' - σ < 1 ∧ (0 < r → 2 * (progress t - progress s) < 1) by
    obtain ⟨hb1, hb2⟩ := hb
    rcases hr0.eq_or_lt with rfl | hr0'
    · simp only [sub_zero, one_mul, mul_zero, zero_mul, add_zero] at hsum
      have h0 : (0 : ℝ) < -m := by linarith
      have h1 : (-m : ℝ) < 1 := by linarith
      have h0' : (0 : ℤ) < -m := by exact_mod_cast h0
      have h1' : -m < (1 : ℤ) := by exact_mod_cast h1
      omega
    · have h0 : (0 : ℝ) < -m := by
        have := mul_pos hr0' (sub_pos.2 hp)
        have := mul_nonneg (sub_nonneg.2 hr1) (sub_pos.2 hσ).le
        linarith
      have h1 : (-m : ℝ) < 1 := by
        have := mul_lt_mul_of_pos_left (hb2 hr0') hr0'
        have := mul_le_mul_of_nonneg_left hb1.le (sub_nonneg.2 hr1)
        linarith
      have h0' : (0 : ℤ) < -m := by exact_mod_cast h0
      have h1' : -m < (1 : ℤ) := by exact_mod_cast h1
      omega
  have hYle : cornerY σ' ≤ cornerY σ := by
    rcases hr1.eq_or_lt with rfl | hr1'
    · linarith
    · by_contra hc
      have := mul_pos (sub_pos.2 hr1') (sub_pos.2 (not_le.1 hc))
      have := mul_nonneg hr0 (sub_pos.2 hp).le
      linarith
  have hps : phase s ≤ progress s + 1 / 2 := by
    simp only [phase]; linarith [smoothTransition.le_one (s + 1 / 2)]
  have hpt : progress t - 1 / 2 ≤ phase t := by
    simp only [phase]; linarith [smoothTransition.nonneg (t + 1 / 2)]
  rcases lt_trichotomy (cornerY σ) 0 with h | h | h
  · have hlt' : σ' < 1 / 128 := by
      by_contra hc
      linarith [cornerY_nonneg (not_lt.1 hc)]
    exact ⟨by linarith, fun _ => by linarith⟩
  · have h1 : 1 / 128 ≤ σ := by
      by_contra hc
      rcases cornerY_cases σ with ⟨h', e⟩ | h' | ⟨⟨h', -⟩, -⟩ | h' | ⟨h', -⟩
      · linarith
      · linarith [(cornerY_corner h').1.2]
      · linarith
      · linarith [(abs_lt.1 h').1]
      · linarith
    have h2 : σ' ≤ 1 - 1 / 128 := by
      by_contra hc
      rcases cornerY_cases σ' with ⟨h', -⟩ | h' | ⟨⟨-, h'⟩, -⟩ | h' | ⟨h', e⟩
      · linarith
      · linarith [(abs_lt.1 h').2]
      · linarith
      · linarith [(cornerY_corner_one h').1.1]
      · linarith
    refine ⟨by linarith, fun hr0' => ?_⟩
    have e' : cornerY σ' = 0 := cornerY_of_middle (by linarith) h2
    rw [h, e'] at hY
    have := mul_pos hr0' (sub_pos.2 hp)
    linarith
  · have hgt : 1 - 1 / 128 < σ := by
      by_contra hc
      linarith [cornerY_nonpos (not_lt.1 hc)]
    exact ⟨by linarith, fun _ => by linarith⟩

/-! ### The bump of the loop -/

@[fun_prop]
lemma contDiff_loopBump : ContDiff ℝ ∞ loopBump :=
  (Torus.contDiff_periodicBump _ (by norm_num)).comp (contDiff_const.mul contDiff_id)

lemma loopBump_add_int (X : ℝ) (k : ℤ) : loopBump (X + k) = loopBump X := by
  rw [loopBump, loopBump, show 16 * (X + k) = 16 * X + k * 16 by ring,
    (Torus.periodic_periodicBump _).int_mul k _]

lemma loopBump_mem (X : ℝ) : loopBump X ∈ Icc (0 : ℝ) (1 / 16) :=
  ⟨Torus.periodicBump_nonneg _ _, Torus.periodicBump_le _ _⟩

lemma loopBump_zero_pos : 0 < loopBump 0 := by
  simpa [loopBump] using Torus.periodicBump_zero (T := 16) (by norm_num)

lemma loopBump_eq {X : ℝ} (h : |X| < 1 / 2) : loopBump X = bend ((64 * X) ^ 2) := by
  rw [loopBump, Torus.periodicBump_eq_of_abs _ (by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]; linarith)]
  congr 1
  rw [Torus.modelScale]; ring

lemma loopBump_eq_zero {X : ℝ} (h : ∀ k : ℤ, 1 / 128 ≤ |X - k|) : loopBump X = 0 := by
  refine Torus.periodicBump_eq_zero _ fun n => ?_
  have := h (-n)
  rw [show (16 : ℝ) * X + n * 16 = 16 * (X - ((-n : ℤ) : ℝ)) by push_cast; ring, abs_mul,
    abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
  linarith

end Canon.Skein.ShellTip
