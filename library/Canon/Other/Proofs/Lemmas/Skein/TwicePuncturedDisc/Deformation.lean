import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Squeeze
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Deformations of the squeezed crossing and its smoothings

Straight homotopies from the squeezed closed crossing to the figure eight, and from its smoothings
to round circles, stay links in the thickened disc.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Module

namespace Canon.Skein.TwicePuncturedDisc

open Closure Skein.Torus

/-- The squeezed single circle, rounded towards the outer loop. -/
def oneCurve (σ t : ℝ) : ℝ × ℝ :=
  ((1 - σ) * squeezeX (ucoord t) + σ * (7 / 2 * sn t),
    cn t * ((1 - σ) * (mcoord t / 10) + σ * (7 / 2)))

lemma contDiff_oneCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => oneCurve p.1 p.2 :=
  (((contDiff_const.sub contDiff_fst).mul
      (contDiff_squeezeX.comp (contDiff_ucoord.comp contDiff_snd))).add
      (contDiff_fst.mul (contDiff_const.mul (contDiff_sn.comp contDiff_snd)))).prodMk
    ((contDiff_cn.comp contDiff_snd).mul (((contDiff_const.sub contDiff_fst).mul
      ((contDiff_mcoord.comp contDiff_snd).div_const 10)).add (contDiff_fst.mul contDiff_const)))

lemma isDiscLink_oneCurve {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsDiscLink (fun _ : Fin 1 => oneCurve σ) fun _ _ => 1 / 2 := by
  obtain ⟨h₀, h₁⟩ := hσ
  have hm : ∀ t, 0 < (1 - σ) * (mcoord t / 10) + σ * (7 / 2) := fun t =>
    lt_blend h₀ h₁ (div_pos (mcoord_pos t) (by norm_num)) (by norm_num)
  refine ⟨fun _ => contDiff_oneCurve.comp (contDiff_const.prodMk contDiff_id),
    fun _ => contDiff_const, fun _ t => mem_twicePuncturedDisc.2 ?_,
    fun _ _ => by norm_num, fun _ t => ?_, fun _ _ => rfl,
    fun i j s t h _ => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · have key : ∀ a b : ℝ, ((1 - σ) * a + σ * b) ^ 2 ≤ (1 - σ) * a ^ 2 + σ * b ^ 2 := fun a b => by
      nlinarith [mul_nonneg (mul_nonneg h₀ (sub_nonneg.2 h₁)) (sq_nonneg (a - b))]
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · have e1 := key (squeezeX (ucoord t)) (7 / 2 * sn t)
      have e2 := key (cn t * mcoord t / 10) (7 / 2 * cn t)
      have e3 : (oneCurve σ t).2 = (1 - σ) * (cn t * mcoord t / 10) + σ * (7 / 2 * cn t) := by
        simp only [oneCurve]; ring
      rw [e3]
      simp only [oneCurve]
      nlinarith [squeezeX_sq_lt (ucoord t), cn_mul_mcoord_sq_le t, sn_sq_add_cn_sq t]
    all_goals
      simp only [oneCurve, Prod.mk.injEq] at h
      have := two_lt_abs_blend h₀ h₁ ((mul_eq_zero.1 h.2).resolve_right (hm t).ne')
        (by norm_num : (2 : ℝ) < 7 / 2)
      rw [h.1] at this
      norm_num at this
  · simp [oneCurve, mcoord, ucoord_add_one, sn_add_one, cn_add_one]
  · simp only [oneCurve, Prod.mk.injEq] at h
    have hS : sn s = sn t := by
      have mono : ∀ {a b : ℝ}, sn a < sn b → (1 - σ) * squeezeX (ucoord a) + σ * (7 / 2 * sn a) <
          (1 - σ) * squeezeX (ucoord b) + σ * (7 / 2 * sn b) := fun {a b} hab =>
        blend_mono h₀ h₁ (squeezeX_strictMono (ucoord_lt hab)) (by linarith)
      rcases lt_trichotomy (sn s) (sn t) with h' | h' | h'
      · exact absurd h.1 (mono h').ne
      · exact h'
      · exact absurd h.1 (mono h').ne'
    refine exists_eq_add_int hS ?_
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cn s ^ 2 = cn t ^ 2 by
      have := sn_sq_add_cn_sq s; have := sn_sq_add_cn_sq t; rw [hS] at *; linarith) with e | e
    · exact e
    · have h2 := h.2
      rw [e] at h2
      have : cn t = 0 := by nlinarith [hm s, hm t]
      rw [e, this, neg_zero]
  · obtain ⟨a, ha, hd⟩ := deriv_ucoord t
    have hu : HasDerivAt ucoord (2 * π * cn t * a) t :=
      hd ▸ (contDiff_ucoord.differentiable (by simp) t).hasDerivAt
    have hmd := (contDiff_mcoord.differentiable (by simp) t).hasDerivAt
    have hD : HasDerivAt (oneCurve σ) _ t :=
      (((hasDerivAt_squeezeX_comp hu).const_mul (1 - σ)).add
        (((hasDerivAt_sn t).const_mul (7 / 2)).const_mul σ)).prodMk
        ((hasDerivAt_cn t).mul (((hmd.div_const 10).const_mul (1 - σ)).add_const (σ * (7 / 2))))
    rw [hD.deriv]
    intro h
    rw [Prod.mk_eq_zero] at h
    by_cases hc : cn t = 0
    · have hs := (sn_cn_ne t).resolve_right (not_not.2 hc)
      have h2 := h.2
      rw [hc, zero_mul, add_zero] at h2
      simp [pi_ne_zero, hs, (hm t).ne'] at h2
    · refine hc ?_
      have hpos : 0 < (1 - σ) * (holeScale * deriv squash (ucoord t / 3) / 3 * a) + σ * (7 / 2) :=
        lt_blend h₀ h₁ (mul_pos (div_pos (mul_pos holeScale_pos (deriv_squash_pos _))
          (by norm_num)) ha) (by norm_num)
      have h2 : (2 * π * cn t) *
          ((1 - σ) * (holeScale * deriv squash (ucoord t / 3) / 3 * a) + σ * (7 / 2)) = 0 := by
        linear_combination h.1
      simpa [pi_ne_zero, hpos.ne'] using h2

/-- The squeezed two circles, rounded towards the inner loops. -/
def twoCurve (i : Fin 2) (σ t : ℝ) : ℝ × ℝ :=
  (![1, -1] i * ((1 - σ) * squeezeX √(twoSq t) + σ * (2 - cn t)),
    sn t * ((1 - σ) * (2 / 5) + σ))

/-- The heights of the two circles on the way to the stack. -/
def twoHeight (i : Fin 2) (σ : ℝ) : ℝ := (1 - σ) * (1 / 2) + σ * ![1 / 4, 3 / 4] i

lemma contDiff_twoCurve (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => twoCurve i p.1 p.2 :=
  (contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul (contDiff_squeezeX.comp
      ((contDiff_twoSq.comp contDiff_snd).sqrt fun p => (twoSq_pos p.2).ne'))).add
      (contDiff_fst.mul (contDiff_const.sub (contDiff_cn.comp contDiff_snd))))).prodMk
    ((contDiff_sn.comp contDiff_snd).mul
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        contDiff_fst))

lemma twoHeight_mem (i : Fin 2) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    twoHeight i σ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := hσ
  fin_cases i <;> simp [twoHeight] <;> constructor <;> nlinarith

lemma twoX_pos {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) (t : ℝ) :
    0 < (1 - σ) * squeezeX √(twoSq t) + σ * (2 - cn t) := by
  have hx : 0 < squeezeX √(twoSq t) := by
    rw [← squeezeX_zero]; exact squeezeX_strictMono (sqrt_pos.2 (twoSq_pos t))
  exact lt_blend h₀ h₁ hx (by nlinarith [sn_sq_add_cn_sq t])

lemma isDiscLink_twoCurve {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsDiscLink (fun i : Fin 2 => twoCurve i σ) fun i _ => twoHeight i σ := by
  obtain ⟨h₀, h₁⟩ := hσ
  have hm : 0 < (1 - σ) * (2 / 5) + σ := by nlinarith
  refine ⟨fun i => (contDiff_twoCurve i).comp (contDiff_const.prodMk contDiff_id),
    fun _ => contDiff_const, fun i t => mem_twicePuncturedDisc.2 ?_,
    fun i _ => twoHeight_mem i ⟨h₀, h₁⟩, fun i t => ?_, fun _ _ => rfl,
    fun i j s t h _ => ?_, fun i t => ?_⟩
  · have hi : (![1, -1] i : ℝ) ^ 2 = 1 := by fin_cases i <;> norm_num
    have hX := twoX_pos h₀ h₁ t
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · simp only [twoCurve, mul_pow, hi, one_mul]
      have hlt : (1 - σ) * squeezeX √(twoSq t) + σ * (2 - cn t) < 7 / 2 :=
        blend_lt h₀ h₁ (by nlinarith [squeezeX_sq_lt √(twoSq t)])
          (by nlinarith [sn_sq_add_cn_sq t])
      have hm' : ((1 - σ) * (2 / 5) + σ) ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul (sn_sq_le_one t) hm' (sq_nonneg _) zero_le_one]
    all_goals
      simp only [twoCurve, Prod.mk.injEq] at h
      have hs := (mul_eq_zero.1 h.2).resolve_right hm.ne'
      have hX' : (1 - σ) * squeezeX √(twoSq t) + σ * (2 - cn t) = 2 := by
        obtain ⟨h, -⟩ := h
        fin_cases i <;> simp at h <;> linarith
      have hc : cn t ^ 2 = 1 := by have := sn_sq_add_cn_sq t; rw [hs] at this; linarith
      rcases sq_eq_one_iff.1 hc with hc | hc
      · have hlt : √(twoSq t) < 9 := by
          rw [Real.sqrt_lt' (by norm_num)]
          have hq : qcoord t = 0 := by simp [qcoord, hc]
          have := bend_le (16 * sn t ^ 2)
          simp only [twoSq, hq, mul_zero, sub_zero, gsq_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num),
            Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
          nlinarith
        have hlt' := squeezeX_strictMono hlt
        rw [squeezeX_nine] at hlt'
        rw [hc] at hX'
        exact (blend_lt h₀ h₁ hlt' (by norm_num)).ne hX'
      · have hlt : 9 < √(twoSq t) := by
          rw [Real.lt_sqrt (by norm_num)]
          have hq : qcoord t = 1 := by simp [qcoord, hc]
          have := le_push (show (1 : ℝ) / 2 ≤ 1 by norm_num)
          simp only [twoSq, hq, gsq, Real.smoothTransition.zero_of_nonpos
            (show (2 : ℝ) - 8 * 1 ≤ 0 by norm_num)]
          nlinarith
        have hlt' := squeezeX_strictMono hlt
        rw [squeezeX_nine] at hlt'
        rw [hc] at hX'
        exact (lt_blend h₀ h₁ hlt' (by norm_num)).ne' hX'
  · simp [twoCurve, twoSq, qcoord, sn_add_one, cn_add_one]
  · simp only [twoCurve, Prod.mk.injEq] at h
    have hij : i = j := by
      have := twoX_pos h₀ h₁ s
      have := twoX_pos h₀ h₁ t
      obtain ⟨h, -⟩ := h
      fin_cases i <;> fin_cases j <;> simp at h <;> first | rfl | linarith
    subst hij
    have hS : sn s = sn t := mul_right_cancel₀ hm.ne' h.2
    have hX := mul_left_cancel₀ (by fin_cases i <;> norm_num) h.1
    refine ⟨rfl, exists_eq_add_int hS ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cn s ^ 2 = cn t ^ 2 by
      have := sn_sq_add_cn_sq s; have := sn_sq_add_cn_sq t; rw [hS] at *; linarith) with e | e
    · exact e
    · have mono : ∀ {a b : ℝ}, 0 < cn a → cn b = -cn a →
          (1 - σ) * squeezeX √(twoSq a) + σ * (2 - cn a) <
            (1 - σ) * squeezeX √(twoSq b) + σ * (2 - cn b) := fun {a b} ha hb => by
        have := twoU_lt (σ := 0) le_rfl zero_le_one ha hb
        simp only [twoU, sub_zero, one_mul, zero_mul, add_zero] at this
        have hx := squeezeX_strictMono this
        rw [hb]
        exact blend_mono h₀ h₁ hx (by linarith)
      rcases lt_trichotomy 0 (cn s) with hc | hc | hc
      · exact absurd hX (mono hc (by linarith)).ne
      · linarith
      · exact absurd hX (mono (show 0 < cn t by linarith) (by linarith)).ne'
  · by_cases hc : cn t = 0
    swap
    · intro h
      have hD : HasDerivAt (fun x => sn x * ((1 - σ) * (2 / 5) + σ)) _ t :=
        (hasDerivAt_sn t).mul_const _
      have hd := (((contDiff_twoCurve i).comp ((contDiff_const (c := σ)).prodMk
        contDiff_id)).differentiable (by simp) t).hasDerivAt
      have hd2 : HasDerivAt (fun x => (twoCurve i σ x).2) ((deriv (twoCurve i σ) t).2) t :=
        (hasFDerivAt_snd (p := twoCurve i σ t)).comp_hasDerivAt t hd
      have := hd2.unique hD
      rw [h] at this
      simp [pi_ne_zero, hc] at this
      linarith
    obtain ⟨a, ha, hg⟩ : ∃ a, 0 < a ∧ HasDerivAt twoSq (a * (π * sn t)) t := by
      have hq : qcoord t = 1 / 2 := by simp [qcoord, hc]
      have hqd : HasDerivAt qcoord (π * sn t) t := by
        have := ((hasDerivAt_cn t).const_sub 1).div_const 2
        simp at this
        exact this.congr_deriv (by ring)
      have hev : twoSq =ᶠ[nhds t] fun x => gsq (qcoord x) := by
        filter_upwards [hqd.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (show (1 : ℝ) / 4 < qcoord t by rw [hq]; norm_num))] with x hx
        rw [twoSq, Real.smoothTransition.zero_of_nonpos (by
          have : (1 : ℝ) / 4 < qcoord x := hx
          linarith)]
        ring
      have hpd := (contDiff_push.differentiable (by simp) (qcoord t)).hasDerivAt
      refine ⟨push (1 / 2) + 1 / 2 * deriv push (1 / 2), ?_, ?_⟩
      · have := le_push (le_refl ((1 : ℝ) / 2))
        have : 0 ≤ deriv push (1 / 2) := monotone_push.deriv_nonneg
        linarith
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have := (hqd.mul (((hqd.const_sub 1).const_mul 64).add (hpd.comp t hqd)))
      refine this.congr_deriv ?_
      simp only [Pi.add_apply, Function.comp_apply, hq]
      ring
    have hD : HasDerivAt (twoCurve i σ) _ t :=
      ((((hasDerivAt_squeezeX_comp (hg.sqrt (twoSq_pos t).ne')).const_mul (1 - σ)).add
        (((hasDerivAt_cn t).const_sub 2).const_mul σ)).const_mul
          (![1, -1] i : ℝ)).prodMk
        ((hasDerivAt_sn t).mul_const ((1 - σ) * (2 / 5) + σ))
    rw [hD.deriv]
    intro h
    rw [Prod.mk_eq_zero] at h
    have hpos : 0 < (1 - σ) * (holeScale * deriv squash (√(twoSq t) / 3) / 3 *
        (a / (2 * √(twoSq t)))) + 2 * σ := by
      linarith [lt_blend h₀ h₁ (c := 0) (mul_pos (div_pos (mul_pos holeScale_pos
        (deriv_squash_pos (√(twoSq t) / 3))) (by norm_num : (0 : ℝ) < 3))
        (div_pos ha (show (0 : ℝ) < 2 * √(twoSq t) by have := twoSq_pos t; positivity)))
        (two_pos (α := ℝ))]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by fin_cases i <;> norm_num) pi_ne_zero)
      ((sn_cn_ne t).resolve_right (not_not.2 hc))) hpos.ne'
      (Eq.trans ?_ h.1 : (![1, -1] i : ℝ) * π * sn t * _ = 0)
    ring

/-- The squeezed crossing, deformed towards the figure eight. -/
def kinkCurve (σ t : ℝ) : ℝ × ℝ :=
  ((1 - σ) * squeezeX (ucoord t) + σ * (3 * sn t),
    sn t * cn t * ((1 - σ) * (4 / 5) + σ * 2))

/-- The heights of the crossing on the way to the figure eight. -/
def kinkHeight (σ t : ℝ) : ℝ :=
  (1 - σ) * Window.height (zcoord t) + σ * (1 / 2 + 1 / 4 * cn t)

lemma contDiff_kinkCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => kinkCurve p.1 p.2 :=
  (((contDiff_const.sub contDiff_fst).mul
      (contDiff_squeezeX.comp (contDiff_ucoord.comp contDiff_snd))).add
      (contDiff_fst.mul (contDiff_const.mul (contDiff_sn.comp contDiff_snd)))).prodMk
    (((contDiff_sn.comp contDiff_snd).mul (contDiff_cn.comp contDiff_snd)).mul
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)))

lemma contDiff_kinkHeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => kinkHeight p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul (contDiff_const.add
      ((contDiff_zcoord.comp contDiff_snd).div_const 8))).add
    (contDiff_fst.mul (contDiff_const.add (contDiff_const.mul (contDiff_cn.comp contDiff_snd))))

lemma isDiscLink_kinkCurve {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsDiscLink (fun _ : Fin 1 => kinkCurve σ) fun _ => kinkHeight σ := by
  obtain ⟨h₀, h₁⟩ := hσ
  have hm : 0 < (1 - σ) * (4 / 5) + σ * 2 := by nlinarith
  refine ⟨fun _ => contDiff_kinkCurve.comp (contDiff_const.prodMk contDiff_id),
    fun _ => contDiff_kinkHeight.comp (contDiff_const.prodMk contDiff_id),
    fun _ t => mem_twicePuncturedDisc.2 ?_, fun _ t => ?_, fun _ t => ?_, fun _ t => ?_,
    fun i j s t h hz => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · simp only [kinkCurve]
      have e1 : ((1 - σ) * squeezeX (ucoord t) + σ * (3 * sn t)) ^ 2 ≤
          (1 - σ) * squeezeX (ucoord t) ^ 2 + σ * (3 * sn t) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg h₀ (sub_nonneg.2 h₁))
          (sq_nonneg (squeezeX (ucoord t) - 3 * sn t))]
      have e2 : (sn t * cn t) ^ 2 ≤ 1 / 4 := by
        nlinarith [sn_sq_add_cn_sq t, sq_nonneg (sn t ^ 2 - cn t ^ 2)]
      have e3 : ((1 - σ) * (4 / 5) + σ * 2) ^ 2 ≤ 4 := by nlinarith
      rw [mul_pow (sn t * cn t)]
      nlinarith [squeezeX_sq_lt (ucoord t), sn_sq_add_cn_sq t,
        mul_le_mul e2 e3 (sq_nonneg _) (by norm_num)]
    all_goals
      simp only [kinkCurve, Prod.mk.injEq] at h
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h.2).resolve_right hm.ne') with hs | hc
      · rw [squeezeX_ucoord_of_sn_eq_zero hs, hs] at h
        norm_num at h
      have := two_lt_abs_blend h₀ h₁ hc (by norm_num : (2 : ℝ) < 3)
      rw [h.1] at this
      norm_num at this
  · obtain ⟨a, b⟩ := Window.height_mem (show |zcoord t| < 3 by linarith [abs_zcoord_lt t])
    have : -1 ≤ cn t ∧ cn t ≤ 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
    simp only [kinkHeight]
    constructor <;> nlinarith
  · simp [kinkCurve, ucoord_add_one, sn_add_one, cn_add_one]
  · simp [kinkHeight, zcoord, wcoord, sn_add_one, cn_add_one]
  · simp only [kinkCurve, Prod.mk.injEq] at h
    have hS : sn s = sn t := by
      have mono : ∀ {a b : ℝ}, sn a < sn b → (1 - σ) * squeezeX (ucoord a) + σ * (3 * sn a) <
          (1 - σ) * squeezeX (ucoord b) + σ * (3 * sn b) := fun {a b} hab =>
        blend_mono h₀ h₁ (squeezeX_strictMono (ucoord_lt hab)) (by linarith)
      rcases lt_trichotomy (sn s) (sn t) with h' | h' | h'
      · exact absurd h.1 (mono h').ne
      · exact h'
      · exact absurd h.1 (mono h').ne'
    refine exists_eq_add_int hS ?_
    by_cases h0 : sn t = 0
    · have hs := sn_sq_add_cn_sq s
      have ht := sn_sq_add_cn_sq t
      rw [hS, h0] at hs
      rw [h0] at ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cn s ^ 2 = cn t ^ 2 by linarith) with e | e
      · exact e
      · exfalso
        have hb := bend_pos (show (0 : ℝ) < 1 / 4 by norm_num)
        have hz1 : ∀ {r : ℝ}, sn r = 0 → cn r = 1 → zcoord r = bend 0 := fun hr hr' => by
          simp [zcoord, wcoord, hr, hr',
            Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 - 2 by norm_num)]
        have hz0 : ∀ {r : ℝ}, sn r = 0 → cn r = -1 → zcoord r = 0 := fun hr hr' => by
          simp [zcoord, wcoord, hr, hr',
            Real.smoothTransition.zero_of_nonpos (show (-4 - 2 : ℝ) ≤ 0 by norm_num)]
        simp only [kinkHeight, Window.height] at hz
        rcases sq_eq_one_iff.1 (show cn t ^ 2 = 1 by linarith) with h1 | h1
        · rw [h1] at e
          rw [hz0 (hS.trans h0) e, hz1 h0 h1, e, h1] at hz
          linarith [lt_blend h₀ h₁ (div_pos hb (by norm_num : (0 : ℝ) < 8)) (one_half_pos (α := ℝ))]
        · rw [h1, neg_neg] at e
          rw [hz1 (hS.trans h0) e, hz0 h0 h1, e, h1] at hz
          linarith [lt_blend h₀ h₁ (div_pos hb (by norm_num : (0 : ℝ) < 8)) (one_half_pos (α := ℝ))]
    · have h2 := mul_right_cancel₀ hm.ne' h.2
      rw [hS] at h2
      exact mul_left_cancel₀ h0 h2
  · obtain ⟨a, ha, hd⟩ := deriv_ucoord t
    have hu : HasDerivAt ucoord (2 * π * cn t * a) t :=
      hd ▸ (contDiff_ucoord.differentiable (by simp) t).hasDerivAt
    have hD : HasDerivAt (kinkCurve σ) _ t :=
      (((hasDerivAt_squeezeX_comp hu).const_mul (1 - σ)).add
        (((hasDerivAt_sn t).const_mul 3).const_mul σ)).prodMk
        (((hasDerivAt_sn t).mul (hasDerivAt_cn t)).mul_const ((1 - σ) * (4 / 5) + σ * 2))
    rw [hD.deriv]
    intro h
    rw [Prod.mk_eq_zero] at h
    by_cases hc : cn t = 0
    · have hs := (sn_cn_ne t).resolve_right (not_not.2 hc)
      have h2 := h.2
      simp [hc, pi_ne_zero, hs] at h2
      linarith
    · refine hc ?_
      have hpos : 0 < (1 - σ) * (holeScale * deriv squash (ucoord t / 3) / 3 * a) + σ * 3 :=
        lt_blend h₀ h₁ (mul_pos (div_pos (mul_pos holeScale_pos (deriv_squash_pos _))
          (by norm_num)) ha) (by norm_num)
      have h2 : (2 * π * cn t) *
          ((1 - σ) * (holeScale * deriv squash (ucoord t / 3) / 3 * a) + σ * 3) = 0 := by
        linear_combination h.1
      simpa [pi_ne_zero, hpos.ne'] using h2

lemma ucoord_add_half (t : ℝ) : ucoord (t + 1 / 2) = -ucoord t := by
  simp only [ucoord, sn, cn, show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, sin_add_pi,
    cos_add_pi]
  ring_nf

lemma kinkCurve_add_half (σ t : ℝ) :
    kinkCurve σ (t + 1 / 2) = (-(kinkCurve σ t).1, (kinkCurve σ t).2) := by
  simp only [kinkCurve, ucoord_add_half, squeezeX_neg, sn, cn,
    show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, sin_add_pi, cos_add_pi]
  ext <;> simp; ring

lemma isDiscLink_switchedKink {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsDiscLink (fun _ : Fin 1 => kinkCurve σ) fun _ t => kinkHeight σ (t + 1 / 2) := by
  have h := isDiscLink_kinkCurve hσ
  refine ⟨h.smooth, fun i => (h.smooth_height i).comp (contDiff_id.add contDiff_const), h.mem,
    fun i t => h.height_mem i _, h.periodic, fun i t => ?_, fun i j s t hv hz => ?_, h.immersion⟩
  · show kinkHeight σ (t + 1 + 1 / 2) = _
    rw [add_right_comm]
    exact h.periodic_height i _
  · obtain ⟨hij, k, hk⟩ := h.injective i j (s + 1 / 2) (t + 1 / 2)
      (by simp only [kinkCurve_add_half, hv]) hz
    exact ⟨hij, k, by linarith⟩

end Canon.Skein.TwicePuncturedDisc

end
