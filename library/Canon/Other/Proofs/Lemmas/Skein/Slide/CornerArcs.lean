import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Skein.Slide.Finger
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two corners at the crossing of a finger and a band

Where the finger crosses the side `x = 1` of a band in the plane of the band the two are joined,
following both directions, by two rounded corners. The lower one is an embedded arc below the
crossing. The upper one goes round the bend of the finger and meets itself only where the finger
comes back over the side, above it.

## Main definitions

* `Canon.Skein.Slide.roundAbs`: the absolute value, rounded near zero.
* `Canon.Skein.Slide.topArc`, `Canon.Skein.Slide.bottomArc`: the plane parts of the two corners,
  with the ends of the finger and of the side.

## Main results

* `Canon.Skein.Slide.topArc_cross`: the upper corner is higher where it comes back.
* `Canon.Skein.Slide.bottomArc_injective`: the lower corner is embedded.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.Slide

/-! ### The rounded absolute value -/

/-- The sign, smoothed on `[-σ, σ]`. -/
def roundSign (σ t : ℝ) : ℝ := 2 * smoothTransition (t / (2 * σ) + 1 / 2) - 1

/-- The absolute value, rounded on `[-σ, σ]` and positive. -/
def roundAbs (σ t : ℝ) : ℝ := t * roundSign σ t + σ / 4 * (1 - roundSign σ t ^ 2)

lemma contDiff_roundSign (σ : ℝ) : ContDiff ℝ ∞ (roundSign σ) :=
  (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.div_const _).add contDiff_const))).sub
    contDiff_const

lemma contDiff_roundAbs (σ : ℝ) : ContDiff ℝ ∞ (roundAbs σ) :=
  (contDiff_id.mul (contDiff_roundSign σ)).add
    (contDiff_const.mul (contDiff_const.sub ((contDiff_roundSign σ).pow 2)))

lemma roundSign_neg (σ t : ℝ) : roundSign σ (-t) = -roundSign σ t := by
  have key : ∀ x : ℝ, smoothTransition x + smoothTransition (1 - x) = 1 := fun x => by
    simp only [smoothTransition, sub_sub_cancel]
    rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
      div_self (smoothTransition.pos_denom x).ne']
  have h := key (t / (2 * σ) + 1 / 2)
  rw [roundSign, roundSign, show -t / (2 * σ) + 1 / 2 = 1 - (t / (2 * σ) + 1 / 2) by ring]
  linarith

lemma roundAbs_neg (σ t : ℝ) : roundAbs σ (-t) = roundAbs σ t := by
  simp only [roundAbs, roundSign_neg]; ring

lemma roundSign_zero (σ : ℝ) : roundSign σ 0 = 0 := by
  have h := roundSign_neg σ 0
  rw [neg_zero] at h
  linarith

/-- The rounding scales with its width. -/
lemma roundAbs_scale {k : ℝ} (hk : k ≠ 0) (σ t : ℝ) :
    roundAbs (k * σ) (k * t) = k * roundAbs σ t := by
  have e : roundSign (k * σ) (k * t) = roundSign σ t := by
    rw [roundSign, roundSign, show 2 * (k * σ) = k * (2 * σ) by ring, mul_div_mul_left _ _ hk]
  simp only [roundAbs, e]; ring

variable {σ : ℝ} (hσ : 0 < σ)
include hσ

lemma roundSign_of_le {t : ℝ} (h : σ ≤ t) : roundSign σ t = 1 := by
  rw [roundSign, smoothTransition.one_of_one_le]
  · norm_num
  · have : 1 / 2 ≤ t / (2 * σ) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith

lemma roundAbs_of_le {t : ℝ} (h : σ ≤ |t|) : roundAbs σ t = |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h
    simp [roundAbs, roundSign_of_le hσ h, abs_of_nonneg ht]
  · rw [abs_of_nonpos ht] at h
    rw [← roundAbs_neg]
    simp [roundAbs, roundSign_of_le hσ h, abs_of_nonpos ht]

lemma hasDerivAt_roundSign (t : ℝ) :
    HasDerivAt (roundSign σ) (deriv smoothTransition (t / (2 * σ) + 1 / 2) / σ) t := by
  have h := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (t / (2 * σ) + 1 / 2)).hasDerivAt.comp t (((hasDerivAt_id' t).div_const (2 * σ)).add_const _)
  exact ((h.const_mul 2).sub_const 1).congr_deriv (by field_simp)

lemma roundSign_pos {t : ℝ} (ht : 0 < t) : 0 < roundSign σ t := by
  rcases le_or_gt σ t with h | h
  · rw [roundSign_of_le hσ h]; exact one_pos
  have hlt : t / (2 * σ) + 1 / 2 ≤ 1 := by
    have : t / (2 * σ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hpos : 0 < t / (2 * σ) := by positivity
  have := smoothTransition_strictMonoOn (a := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    ⟨by linarith, hlt⟩ (by linarith : (1 / 2 : ℝ) < t / (2 * σ) + 1 / 2)
  have h0 := roundSign_zero σ
  simp only [roundSign, zero_div, zero_add] at h0 ⊢
  linarith

lemma roundSign_le {t : ℝ} (ht : 0 ≤ t) : roundSign σ t ≤ 2 / σ * t := by
  have h := (convex_univ (𝕜 := ℝ)).image_sub_le_mul_sub_of_deriv_le
    (f := roundSign σ) (contDiff_roundSign σ).continuous.continuousOn
    ((contDiff_roundSign σ).differentiable (by simp)).differentiableOn (C := 2 / σ)
    (fun x _ => by
      rw [(hasDerivAt_roundSign hσ x).deriv]
      exact div_le_div_of_nonneg_right (deriv_smoothTransition_le_two _) hσ.le)
    0 (mem_univ _) t (mem_univ _) ht
  simpa [roundSign_zero] using h

/-- The rounded absolute value increases from zero on. -/
lemma deriv_roundAbs_pos {t : ℝ} (ht : 0 < t) : 0 < deriv (roundAbs σ) t := by
  have hS := hasDerivAt_roundSign hσ t
  have h : HasDerivAt (roundAbs σ) (1 * roundSign σ t +
      t * (deriv smoothTransition (t / (2 * σ) + 1 / 2) / σ) +
      σ / 4 * -((2 : ℕ) * roundSign σ t ^ (2 - 1) *
        (deriv smoothTransition (t / (2 * σ) + 1 / 2) / σ))) t :=
    ((hasDerivAt_id' t).mul hS).add (((hS.pow 2).const_sub 1).const_mul (σ / 4))
  rw [h.deriv]
  have hm := div_nonneg smoothTransition.monotone.deriv_nonneg hσ.le
    (a := deriv smoothTransition (t / (2 * σ) + 1 / 2))
  have hb : 0 ≤ t - σ / 2 * roundSign σ t := by
    have h1 := mul_le_mul_of_nonneg_left (roundSign_le hσ ht.le) (half_pos hσ).le
    rw [show σ / 2 * (2 / σ * t) = t by field_simp] at h1
    linarith
  have := mul_nonneg hm hb
  have := roundSign_pos hσ ht
  simp only [Nat.cast_ofNat, pow_one, show 2 - 1 = 1 from rfl]
  nlinarith

lemma strictMonoOn_roundAbs : StrictMonoOn (roundAbs σ) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiff_roundAbs σ).continuous.continuousOn
    fun t ht => deriv_roundAbs_pos hσ (by simpa [interior_Ici] using ht)

lemma roundAbs_pos (t : ℝ) : 0 < roundAbs σ t := by
  suffices h : ∀ t, 0 ≤ t → 0 < roundAbs σ t by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · rw [← roundAbs_neg]; exact h _ (by linarith)
  intro t ht
  have h0 : 0 < roundAbs σ 0 := by simp [roundAbs, roundSign_zero]; linarith
  exact h0.trans_le ((strictMonoOn_roundAbs hσ).monotoneOn (mem_Ici.2 le_rfl) ht ht)

/-- A bound on both sides of zero. -/
lemma roundAbs_le {t r : ℝ} (hr : σ ≤ r) (h : |t| ≤ r) : roundAbs σ t ≤ r := by
  have h' : roundAbs σ t = roundAbs σ |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, roundAbs_neg]
  rw [h']
  refine le_of_le_of_eq ?_ ((roundAbs_of_le hσ (hr.trans (le_abs_self r))).trans
    (abs_of_nonneg (hσ.le.trans hr)))
  exact (strictMonoOn_roundAbs hσ).monotoneOn (abs_nonneg t) (mem_Ici.2 (hσ.le.trans hr)) h

/-- Of two parameters with one value the earlier one is negative. -/
lemma roundAbs_eq {s t : ℝ} (hst : s < t) (h : roundAbs σ s = roundAbs σ t) : s < 0 ∧ 0 < t := by
  constructor
  · by_contra hs
    exact ((strictMonoOn_roundAbs hσ) (mem_Ici.2 (not_lt.1 hs))
      (mem_Ici.2 ((not_lt.1 hs).trans hst.le)) hst).ne h
  · by_contra ht
    rw [← roundAbs_neg σ s, ← roundAbs_neg σ t] at h
    exact ((strictMonoOn_roundAbs hσ) (mem_Ici.2 (neg_nonneg.2 (not_lt.1 ht)))
      (mem_Ici.2 (by linarith [not_lt.1 ht])) (neg_lt_neg hst)).ne h.symm

omit hσ

/-! ### The plane of the crossing -/

/-- The plane of the band in the two lengths at the crossing. -/
def squarePlane (v : ℝ × ℝ) : ℝ × ℝ :=
  (-1 + fingerBump (-1 + 16 * v.2), -1 + 16 * (v.2 - v.1))

lemma contDiff_squarePlane : ContDiff ℝ ∞ squarePlane :=
  (contDiff_const.add
    (contDiff_fingerBump.comp (contDiff_const.add (contDiff_const.mul contDiff_snd)))).prodMk
    (contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_fst)))

lemma squarePlane_fst_mem (v : ℝ × ℝ) : (squarePlane v).1 ∈ Icc (-1 : ℝ) (3 / 2) := by
  have h := fingerBump_mem (-1 + 16 * v.2)
  simp only [squarePlane, mem_Icc] at h ⊢
  constructor <;> linarith [h.1, h.2]

lemma fingerBump_of_abs_le {y : ℝ} (h : |y| ≤ 3 / 2) : fingerBump y = 2 + (1 - y ^ 2) / 2 := by
  rw [fingerBump, fingerCutoff_eq_one h, mul_one]

/-- Near the first crossing the bend of the finger takes a value again only opposite. -/
lemma eq_neg_of_fingerBump_eq {y y' : ℝ} (h : |y + 1| ≤ 1 / 4)
    (e : fingerBump y = fingerBump y') (hne : y' ≠ y) : y' = -y := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [fingerBump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)] at e
  rcases le_or_gt |y'| (3 / 2) with hy | hy
  · rw [fingerBump_of_abs_le hy] at e
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 (show y' ^ 2 = y ^ 2 by linarith)).resolve_left hne
  · exfalso
    have hsq : 9 / 4 < y' ^ 2 := by nlinarith [sq_abs y', abs_nonneg y']
    obtain ⟨c, c'⟩ := fingerCutoff_mem y'
    have : fingerBump y' ≤ 11 / 8 := by
      rw [fingerBump]
      nlinarith
    nlinarith

/-! ### The two corners -/

/-- The place on the two axes of the parameter of the upper corner. -/
def topTime (u : ℝ) : ℝ := 3 / 32 * (u - 1 + smoothTransition (2 * u - 7 / 30))

/-- The place on the two axes of the parameter of the lower corner. -/
def bottomTime (u : ℝ) : ℝ := (3 * u - 1) / 32 - smoothTransition (6 / 5 * u - 2 / 25) / 32

/-- The two lengths along the upper corner: down the side, then on along the finger. -/
def topLengths (σ u : ℝ) : ℝ × ℝ :=
  (topTime u - roundAbs σ (topTime u), topTime u + roundAbs σ (topTime u))

/-- The two lengths along the lower corner: along the finger, then on down the side. -/
def bottomLengths (σ u : ℝ) : ℝ × ℝ :=
  (bottomTime u + roundAbs σ (bottomTime u), bottomTime u - roundAbs σ (bottomTime u))

/-- The plane part of the upper corner. -/
def topArc (σ u : ℝ) : ℝ × ℝ := squarePlane (topLengths σ u)

/-- The plane part of the lower corner. -/
def bottomArc (σ u : ℝ) : ℝ × ℝ := squarePlane (bottomLengths σ u)

/-- The height of the upper corner, that of the finger. -/
def topHeight (η σ u : ℝ) : ℝ := fingerHeight η (-1 + 16 * (topLengths σ u).2)

lemma topArc_snd (σ u : ℝ) : (topArc σ u).2 = -1 + 32 * roundAbs σ (topTime u) := by
  simp only [topArc, topLengths, squarePlane]; ring

lemma bottomArc_snd (σ u : ℝ) : (bottomArc σ u).2 = -1 - 32 * roundAbs σ (bottomTime u) := by
  simp only [bottomArc, bottomLengths, squarePlane]; ring

lemma contDiff_topTime : ContDiff ℝ ∞ topTime :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).add
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

lemma contDiff_bottomTime : ContDiff ℝ ∞ bottomTime :=
  (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _).sub
    ((smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _)

lemma contDiff_topLengths (σ : ℝ) : ContDiff ℝ ∞ (topLengths σ) :=
  (contDiff_topTime.sub ((contDiff_roundAbs σ).comp contDiff_topTime)).prodMk
    (contDiff_topTime.add ((contDiff_roundAbs σ).comp contDiff_topTime))

lemma contDiff_bottomLengths (σ : ℝ) : ContDiff ℝ ∞ (bottomLengths σ) :=
  (contDiff_bottomTime.add ((contDiff_roundAbs σ).comp contDiff_bottomTime)).prodMk
    (contDiff_bottomTime.sub ((contDiff_roundAbs σ).comp contDiff_bottomTime))

lemma contDiff_topArc (σ : ℝ) : ContDiff ℝ ∞ (topArc σ) :=
  contDiff_squarePlane.comp (contDiff_topLengths σ)

lemma contDiff_bottomArc (σ : ℝ) : ContDiff ℝ ∞ (bottomArc σ) :=
  contDiff_squarePlane.comp (contDiff_bottomLengths σ)

lemma contDiff_topHeight (η σ : ℝ) : ContDiff ℝ ∞ (topHeight η σ) :=
  (contDiff_const.mul ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    contDiff_fingerCutoff)).comp
      (contDiff_const.add (contDiff_const.mul (contDiff_topLengths σ).snd))

lemma deriv_topTime_pos (u : ℝ) : 0 < deriv topTime u := by
  have h := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 * u - 7 / 30)).hasDerivAt.comp u
      (((hasDerivAt_id' u).const_mul 2).sub_const (7 / 30))
  have hd : HasDerivAt topTime _ u := (((hasDerivAt_id' u).sub_const 1).add h).const_mul (3 / 32)
  rw [hd.deriv]
  have : 0 ≤ deriv smoothTransition (2 * u - 7 / 30) := smoothTransition.monotone.deriv_nonneg
  linarith

lemma deriv_bottomTime_pos (u : ℝ) : 0 < deriv bottomTime u := by
  have h := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (6 / 5 * u - 2 / 25)).hasDerivAt.comp u
      (((hasDerivAt_id' u).const_mul (6 / 5)).sub_const (2 / 25))
  have hd : HasDerivAt bottomTime _ u :=
    ((((hasDerivAt_id' u).const_mul 3).sub_const 1).div_const 32).sub (h.div_const 32)
  rw [hd.deriv]
  have := deriv_smoothTransition_le_two (6 / 5 * u - 2 / 25)
  linarith

lemma strictMono_topTime : StrictMono topTime := strictMono_of_deriv_pos deriv_topTime_pos

lemma strictMono_bottomTime : StrictMono bottomTime := strictMono_of_deriv_pos deriv_bottomTime_pos

lemma topTime_of_le {u : ℝ} (h : u ≤ 1 / 30) : topTime u = 3 / 32 * (u - 1) := by
  rw [topTime, smoothTransition.zero_of_nonpos (by linarith), add_zero]

lemma topTime_of_ge {u : ℝ} (h : 29 / 30 ≤ u) : topTime u = 3 / 32 * u := by
  rw [topTime, smoothTransition.one_of_one_le (by linarith)]; ring

lemma bottomTime_of_le {u : ℝ} (h : u ≤ 1 / 30) : bottomTime u = (3 * u - 1) / 32 := by
  rw [bottomTime, smoothTransition.zero_of_nonpos (by linarith), zero_div, sub_zero]

lemma bottomTime_of_ge {u : ℝ} (h : 29 / 30 ≤ u) : bottomTime u = (3 * u - 2) / 32 := by
  rw [bottomTime, smoothTransition.one_of_one_le (by linarith)]; ring

variable (hσ' : σ ≤ 1 / 256)
include hσ hσ'

/-- The first end of the upper corner runs down the side. -/
lemma topArc_of_le {u : ℝ} (h : u ≤ 1 / 30) : topArc σ u = (1, 2 - 3 * u) := by
  have e := topTime_of_le h
  have hr : roundAbs σ (topTime u) = -topTime u := by
    rw [roundAbs_of_le hσ, abs_of_nonpos (by linarith)]
    rw [abs_of_nonpos (by linarith)]; linarith
  simp only [topArc, topLengths, squarePlane, hr, add_neg_cancel, mul_zero, add_zero,
    (fingerBump_eq_two_iff (-1)).2 (.inr rfl)]
  rw [e]
  ext <;> ring

/-- The last end of the upper corner runs up the first side. -/
lemma topArc_of_ge {u : ℝ} (h : 29 / 30 ≤ u) : topArc σ u = (-1, 3 * u - 1) := by
  have e := topTime_of_ge h
  have hr : roundAbs σ (topTime u) = topTime u := by
    rw [roundAbs_of_le hσ, abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)]; linarith
  simp only [topArc, topLengths, squarePlane, hr, sub_self]
  rw [e]
  rw [fingerBump_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)]
  ext <;> ring

/-- The first end of the lower corner runs up the first side. -/
lemma bottomArc_of_le {u : ℝ} (h : u ≤ 1 / 30) : bottomArc σ u = (-1, 3 * u - 2) := by
  have e := bottomTime_of_le h
  have hr : roundAbs σ (bottomTime u) = -bottomTime u := by
    rw [roundAbs_of_le hσ, abs_of_nonpos (by linarith)]
    rw [abs_of_nonpos (by linarith)]; linarith
  simp only [bottomArc, bottomLengths, squarePlane, hr]
  rw [e]
  rw [fingerBump_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)]
  ext <;> ring

/-- The last end of the lower corner runs down the side. -/
lemma bottomArc_of_ge {u : ℝ} (h : 29 / 30 ≤ u) : bottomArc σ u = (1, 1 - 3 * u) := by
  have e := bottomTime_of_ge h
  have hr : roundAbs σ (bottomTime u) = bottomTime u := by
    rw [roundAbs_of_le hσ, abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)]; linarith
  simp only [bottomArc, bottomLengths, squarePlane, hr, sub_self, mul_zero, add_zero,
    (fingerBump_eq_two_iff (-1)).2 (.inr rfl)]
  rw [e]
  ext <;> ring

/-- The middle of the upper corner lies above the crossing, below the ends. -/
lemma topArc_middle {u : ℝ} (hu : u ∈ Icc (1 / 30 : ℝ) (29 / 30)) :
    (topArc σ u).2 ∈ Ioc (-1 : ℝ) (19 / 10) := by
  have h0 := strictMono_topTime.monotone hu.1
  have h1 := strictMono_topTime.monotone hu.2
  rw [topTime_of_le le_rfl] at h0
  rw [topTime_of_ge le_rfl] at h1
  have hle := roundAbs_le hσ (r := 29 / 320) (by linarith)
    (show |topTime u| ≤ 29 / 320 from abs_le.2 ⟨by linarith, by linarith⟩)
  rw [topArc_snd, mem_Ioc]
  constructor <;> linarith [roundAbs_pos hσ (topTime u)]

/-- The middle of the lower corner lies below the crossing, above the ends. -/
lemma bottomArc_middle {u : ℝ} (hu : u ∈ Icc (1 / 30 : ℝ) (29 / 30)) :
    (bottomArc σ u).2 ∈ Ico (-(19 / 10) : ℝ) (-1) := by
  have h0 := strictMono_bottomTime.monotone hu.1
  have h1 := strictMono_bottomTime.monotone hu.2
  rw [bottomTime_of_le le_rfl] at h0
  rw [bottomTime_of_ge le_rfl] at h1
  have hle := roundAbs_le hσ (r := 9 / 320) (by linarith)
    (show |bottomTime u| ≤ 9 / 320 from abs_le.2 ⟨by linarith, by linarith⟩)
  rw [bottomArc_snd, mem_Ico]
  constructor <;> linarith [roundAbs_pos hσ (bottomTime u)]

omit hσ' in
/-- Before the crossing the finger length of a corner stays near zero. -/
lemma add_roundAbs_mem {T : ℝ} (h : T ≤ σ) : T + roundAbs σ T ∈ Icc (-σ) (2 * σ) := by
  have hp := roundAbs_pos hσ T
  rcases le_or_gt T (-σ) with hT | hT
  · rw [roundAbs_of_le hσ (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith), mem_Icc]
    constructor <;> linarith
  · have := roundAbs_le hσ (r := σ) le_rfl (abs_le.2 ⟨hT.le, h⟩)
    exact ⟨by linarith, by linarith⟩

/-- **Where the upper corner comes back it is higher.** -/
theorem topArc_cross {η a b : ℝ} (hη : 0 < η) (hab : a < b) (e : topArc σ a = topArc σ b) :
    topHeight η σ a < topHeight η σ b := by
  have hG : roundAbs σ (topTime a) = roundAbs σ (topTime b) := by
    have := congrArg Prod.snd e
    rw [topArc_snd, topArc_snd] at this
    linarith
  have hT := strictMono_topTime hab
  obtain ⟨ha, -⟩ := roundAbs_eq hσ hT hG
  obtain ⟨c0, c1⟩ := add_roundAbs_mem hσ (T := topTime a) (by linarith)
  set y := -1 + 16 * (topLengths σ a).2 with hy
  set y' := -1 + 16 * (topLengths σ b).2 with hy'
  have hyy : y < y' := by simp only [hy, hy', topLengths]; linarith
  have hsmall : |y + 1| ≤ 1 / 4 := by
    simp only [hy, topLengths]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hb : fingerBump y = fingerBump y' := by
    have := congrArg Prod.fst e
    simp only [topArc, squarePlane] at this
    exact add_left_cancel this
  have key := eq_neg_of_fingerBump_eq hsmall hb hyy.ne'
  obtain ⟨h1, h2⟩ := abs_le.1 hsmall
  simp only [topHeight, ← hy, ← hy']
  rw [fingerHeight_of_nonpos (show y ≤ 0 by linarith), fingerHeight,
    smoothTransition.one_of_one_le (by linarith),
    fingerCutoff_eq_one (abs_le.2 ⟨by linarith, by linarith⟩), mul_one, mul_one]
  exact hη

/-- The lower corner is embedded. -/
theorem bottomArc_injective : Function.Injective (bottomArc σ) := by
  suffices key : ∀ a b, a < b → bottomArc σ a ≠ bottomArc σ b by
    intro a b e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    exacts [key a b h e, key b a h e.symm]
  intro a b hab e
  have hG : roundAbs σ (bottomTime a) = roundAbs σ (bottomTime b) := by
    have := congrArg Prod.snd e
    rw [bottomArc_snd, bottomArc_snd] at this
    linarith
  have hT := strictMono_bottomTime hab
  obtain ⟨-, hb⟩ := roundAbs_eq hσ hT hG
  obtain ⟨c0, c1⟩ := add_roundAbs_mem hσ (T := -bottomTime b) (by linarith)
  rw [roundAbs_neg] at c0 c1
  set y := -1 + 16 * (bottomLengths σ b).2 with hy
  set y' := -1 + 16 * (bottomLengths σ a).2 with hy'
  have hyy : y' < y := by simp only [hy, hy', bottomLengths]; linarith
  have hsmall : |y + 1| ≤ 1 / 4 := by
    simp only [hy, bottomLengths]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hbump : fingerBump y = fingerBump y' := by
    have := congrArg Prod.fst e
    simp only [bottomArc, squarePlane] at this
    exact add_left_cancel this.symm
  have key := eq_neg_of_fingerBump_eq hsmall hbump hyy.ne
  obtain ⟨h1, h2⟩ := abs_le.1 hsmall
  linarith

omit hσ' in
/-- The velocity of a rounded corner read in the plane does not vanish. -/
lemma deriv_squarePlane_corner_ne_zero (hσ' : σ ≤ 1 / 256) {R : ℝ → ℝ}
    (hR : ContDiff ℝ ∞ R) {u : ℝ} (hR' : 0 < deriv R u) {e : ℝ} (he : e = 1 ∨ e = -1) :
    deriv (fun x => squarePlane
      (R x - e * roundAbs σ (R x), R x + e * roundAbs σ (R x))) u ≠ 0 := by
  intro h
  have hRd := (hR.differentiable (by simp) u).hasDerivAt
  have hG := ((contDiff_roundAbs σ).differentiable (by simp) (R u)).hasDerivAt.comp u hRd
  set g := deriv (roundAbs σ) (R u) with hg
  have hc : HasDerivAt (fun x => R x + e * roundAbs σ (R x))
      (deriv R u + e * (g * deriv R u)) u := hRd.add (hG.const_mul e)
  have hy : HasDerivAt (fun x => -1 + 16 * ((R x + e * roundAbs σ (R x)) -
      (R x - e * roundAbs σ (R x)))) (16 * ((deriv R u + e * (g * deriv R u)) -
        (deriv R u - e * (g * deriv R u)))) u :=
    ((hc.sub (hRd.sub (hG.const_mul e))).const_mul 16).const_add (-1)
  have hsm : ContDiff ℝ ∞ fun x => squarePlane
      (R x - e * roundAbs σ (R x), R x + e * roundAbs σ (R x)) :=
    contDiff_squarePlane.comp ((hR.sub (contDiff_const.mul ((contDiff_roundAbs σ).comp hR))).prodMk
      (hR.add (contDiff_const.mul ((contDiff_roundAbs σ).comp hR))))
  have hd := (hsm.differentiable (by simp) u).hasDerivAt
  rw [h] at hd
  have h0 : g = 0 := by
    have := HasDerivAt.unique
      (f := fun x => -1 + 16 * ((R x + e * roundAbs σ (R x)) - (R x - e * roundAbs σ (R x))))
      (f₀' := (0 : ℝ)) ?_ hy
    rotate_left
    · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hd).congr_deriv (by simp)
    rcases he with rfl | rfl <;>
      exact (mul_eq_zero.1 (show g * deriv R u = 0 by linarith)).resolve_right hR'.ne'
  have hR0 : |R u| ≤ σ := by
    by_contra hlt
    rw [not_le] at hlt
    rw [hg] at h0
    rcases lt_abs.1 hlt with hp | hn
    · have hev : roundAbs σ =ᶠ[𝓝 (R u)] id := by
        filter_upwards [eventually_gt_nhds hp] with t ht
        rw [roundAbs_of_le hσ (ht.le.trans (le_abs_self t)), abs_of_pos (hσ.trans ht), id]
      simp [hev.deriv_eq] at h0
    · have hev : roundAbs σ =ᶠ[𝓝 (R u)] fun t => -t := by
        filter_upwards [eventually_lt_nhds (show R u < -σ by linarith)] with t ht
        rw [roundAbs_of_le hσ (le_trans (by linarith) (neg_le_abs t)), abs_of_neg (by linarith)]
      simp [hev.deriv_eq] at h0
  have hle := roundAbs_le hσ le_rfl hR0
  have hpos := roundAbs_pos hσ (R u)
  obtain ⟨r0, r1⟩ := abs_le.1 hR0
  have hsmall : |-1 + 16 * (R u + e * roundAbs σ (R u))| < 3 / 2 := by
    rcases he with rfl | rfl <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hx : HasDerivAt (fun x => -1 + fingerBump (-1 + 16 * (R x + e * roundAbs σ (R x))))
      (-(-1 + 16 * (R u + e * roundAbs σ (R u))) *
        (16 * (deriv R u + e * (g * deriv R u)))) u :=
    ((hasDerivAt_fingerBump hsmall).comp u ((hc.const_mul 16).const_add (-1))).const_add (-1)
  have hne := HasDerivAt.unique (f₀' := (0 : ℝ))
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hd).congr_deriv (by simp))
    hx
  simp only [h0, zero_mul, mul_zero, add_zero] at hne
  rcases mul_eq_zero.1 hne.symm with h' | h'
  · rcases he with rfl | rfl <;> linarith
  · linarith

lemma deriv_topArc_ne_zero (u : ℝ) : deriv (topArc σ) u ≠ 0 := by
  have := deriv_squarePlane_corner_ne_zero hσ hσ' contDiff_topTime (deriv_topTime_pos u)
    (e := 1) (.inl rfl)
  simp only [one_mul] at this
  exact this

lemma deriv_bottomArc_ne_zero (u : ℝ) : deriv (bottomArc σ) u ≠ 0 := by
  have := deriv_squarePlane_corner_ne_zero hσ hσ' contDiff_bottomTime (deriv_bottomTime_pos u)
    (e := -1) (.inr rfl)
  simp only [neg_mul, one_mul, sub_neg_eq_add, ← sub_eq_add_neg] at this
  exact this

end Canon.Skein.Slide

end
