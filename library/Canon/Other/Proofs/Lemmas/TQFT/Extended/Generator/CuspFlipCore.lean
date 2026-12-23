import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Conj
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Cubic
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.MorseProfiles

/-!
# The saddle beside a fold

Three strands are the zeros of the cubic `-y ^ 3 + y`, one is that of `-y ^ 3 - y`. A saddle on
the two lower strands followed by the fold of the two upper ones is, up to sweeps, the reflection
of the opposite saddle followed by its fold: both are interpolated to families of cubics with a
single critical point, which differ by a translation of their constant terms.

## Main definitions

* `Bord2.splitBand`, `Bord2.straightBand`, `Bord2.foldBand`: the three cubic curves.
* `Bord2.splitFoldBand`, `Bord2.straightFoldBand`: their composites.

## Main results

* `Bord2.isConj_mergeFold`: the conjugacy.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open Real (smoothTransition)

/-- The half of the shape of a splitting, as a difference of two steps. -/
def splitHalf (t : ℝ) : ℝ := (ramp (1 / 4) (3 / 4) t - ramp (5 / 4) (7 / 4) t) / 2

theorem splitHalf_eq (t : ℝ) : splitHalf t = splitShape t / 4 := by
  simp only [splitHalf, splitShape, capCupFn, elbowFn, ramp]
  ring_nf

theorem contDiff_splitHalf : ContDiff ℝ ∞ splitHalf :=
  ((contDiff_ramp _ _).sub (contDiff_ramp _ _)).div_const 2

theorem splitHalf_mem (t : ℝ) : splitHalf t ∈ Icc (0 : ℝ) (1 / 2) := by
  rw [splitHalf_eq]
  have := splitShape_mem t
  constructor <;> linarith [this.1, this.2]

theorem splitHalf_eq_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 7 / 4 ≤ t) : splitHalf t = 0 := by
  rw [splitHalf_eq, splitShape_eq_zero h, zero_div]

theorem hasDerivAt_splitHalf (t : ℝ) : HasDerivAt splitHalf
    ((deriv (ramp (1 / 4) (3 / 4)) t - deriv (ramp (5 / 4) (7 / 4)) t) / 2) t :=
  ((hasDerivAt_ramp _ _ t).sub (hasDerivAt_ramp _ _ t)).div_const 2

/-- No cubic whose coefficients are those of the end of a fold has a double root. -/
theorem fold_end_ne {ρ a y : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (ha : a ≤ max 0 (1 - 2 * ρ))
    (h₁ : a = 3 * y ^ 2) (h₂ : -(1 - ρ) / 2 = -2 * y ^ 3) (h0 : a ≠ 0 ∨ ρ ≠ 1) : False := by
  rcases le_max_iff.1 ha with h | h
  · have hy : y = 0 := by nlinarith [sq_nonneg y]
    subst hy
    norm_num at h₁ h₂
    exact h0.elim (fun h ↦ h h₁) fun h ↦ h (by linarith)
  · have hy : y ^ 2 ≤ (1 - 2 * ρ) / 3 := by linarith
    have hy' : |y| ≤ 3 / 5 := abs_le.2 ⟨by nlinarith [hρ.1], by nlinarith [hρ.1]⟩
    have : y ^ 3 ≤ 3 / 5 * ((1 - 2 * ρ) / 3) := by
      nlinarith [mul_le_mul_of_nonneg_right ((le_abs_self y).trans hy') (sq_nonneg y)]
    nlinarith [hρ.1]

section Curves

variable (c : ℝ)

/-- The linear term between those of the bottom of the saddle and of the critical family. -/
def bottomLin (t : ℝ) : ℝ :=
  (1 - c) * (1 - splitHalf t - 2 * ramp 3 4 t) + c * (1 - 2 * ramp (1 / 4) (3 / 4) t)

/-- The constant term between those of the bottom of the saddle and of the critical family. -/
def bottomConst (t : ℝ) : ℝ :=
  splitHalf t - ((1 - c) * ramp (9 / 4) (11 / 4) t + c * ramp (3 / 2) (11 / 4) t - ramp 3 4 t) / 2

/-- The linear term between those of the top of the saddle and of the critical family. -/
def topLin (t : ℝ) : ℝ := (1 - c) * (1 - 2 * ramp 3 4 t) + c * (1 - 2 * ramp (1 / 4) (3 / 4) t)

/-- The constant term between those of the top of the saddle and of the critical family. -/
def topConst (t : ℝ) : ℝ :=
  -((1 - c) * ramp (9 / 4) (11 / 4) t + c * ramp (1 / 8) (11 / 4) t - ramp 3 4 t) / 2

/-- The linear term of the critical family. -/
def critLin (t : ℝ) : ℝ := 1 - 2 * ramp (1 / 4) (3 / 4) t

/-- The constant term between the bottom of the critical family and the reflection of its top. -/
def critConst (t : ℝ) : ℝ :=
  (1 - c) * (splitHalf t - (ramp (3 / 2) (11 / 4) t - ramp 3 4 t) / 2) +
    c * ((ramp (1 / 8) (11 / 4) t - ramp 3 4 t) / 2)

theorem contDiff_bottomLin : ContDiff ℝ ∞ (bottomLin c) :=
  (contDiff_const.mul ((contDiff_const.sub contDiff_splitHalf).sub
    (contDiff_const.mul (contDiff_ramp _ _)))).add
    (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (contDiff_ramp _ _))))

theorem contDiff_bottomConst : ContDiff ℝ ∞ (bottomConst c) :=
  contDiff_splitHalf.sub ((((contDiff_const.mul (contDiff_ramp _ _)).add
    (contDiff_const.mul (contDiff_ramp _ _))).sub (contDiff_ramp _ _)).div_const 2)

theorem contDiff_topLin : ContDiff ℝ ∞ (topLin c) :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (contDiff_ramp _ _)))).add
    (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (contDiff_ramp _ _))))

theorem contDiff_topConst : ContDiff ℝ ∞ (topConst c) :=
  (((contDiff_const.mul (contDiff_ramp _ _)).add
    (contDiff_const.mul (contDiff_ramp _ _))).sub (contDiff_ramp _ _)).neg.div_const 2

variable {c}

theorem isCubicRegular_bottom (hc : c ∈ Icc (0 : ℝ) 1) :
    IsCubicRegular (bottomLin c) (bottomConst c) := by
  intro t y hA hK hD
  have dA : HasDerivAt (bottomLin c) _ t :=
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_splitHalf t)).sub
      ((hasDerivAt_ramp 3 4 t).const_mul 2)).const_mul (1 - c)).add
      (((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_ramp (1 / 4) (3 / 4) t).const_mul 2)).const_mul c)
  have dK : HasDerivAt (bottomConst c) _ t :=
    (hasDerivAt_splitHalf t).sub ((((hasDerivAt_ramp (9 / 4) (11 / 4) t).const_mul (1 - c)).add
      ((hasDerivAt_ramp (3 / 2) (11 / 4) t).const_mul c))|>.sub
        (hasDerivAt_ramp 3 4 t) |>.div_const 2)
  rw [dA.deriv, dK.deriv] at hD
  simp only [bottomLin, bottomConst] at hA hK
  obtain ⟨hc₀, hc₁⟩ := hc
  have m₀ := ramp_mem (1 / 4) (3 / 4) t
  have m₂ := ramp_mem 3 4 t
  rcases le_or_gt (11 / 4) t with h | h
  · rw [splitHalf_eq_zero (Or.inr (by linarith)), ramp_of_ge (by norm_num) h,
      ramp_of_ge (by norm_num) h] at hK
    rw [splitHalf_eq_zero (Or.inr (by linarith)),
      ramp_of_ge (t := t) (u := 1 / 4) (by norm_num) (by linarith)] at hA
    refine fold_end_ne m₂ (y := y) (a := (1 - c) * (1 - 2 * ramp 3 4 t) - c) ?_
      (by linarith) (by linarith) ?_
    · rcases le_total (ramp 3 4 t) (1 / 2) with h' | h'
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
    · by_contra! hh
      rw [hh.2] at hh
      nlinarith [hh.1]
  rw [ramp_of_le (u := 3) (by norm_num) (by linarith)] at hA hK
  rw [deriv_ramp_eq_zero (u := 3) (by norm_num) (Or.inl (by linarith))] at hD
  have p₀ : 0 ≤ deriv (ramp (1 / 4) (3 / 4)) t := deriv_ramp_nonneg (by norm_num)
  have p₁ : 0 ≤ deriv (ramp (5 / 4) (7 / 4)) t := deriv_ramp_nonneg (by norm_num)
  have q₁ : 0 ≤ deriv (ramp (9 / 4) (11 / 4)) t := deriv_ramp_nonneg (by norm_num)
  have q₂ : 0 ≤ deriv (ramp (3 / 2) (11 / 4)) t := deriv_ramp_nonneg (by norm_num)
  have hS := splitHalf_mem t
  have hy : |y| ≤ 3 / 5 := by
    have : (1 - c) * (1 - splitHalf t - 2 * 0) + c * (1 - 2 * ramp (1 / 4) (3 / 4) t) ≤ 1 := by
      nlinarith [mul_nonneg hc₀ m₀.1, mul_nonneg (sub_nonneg.2 hc₁) hS.1]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
  have hcy : 0 < 1 - (1 - c) * y := by nlinarith
  rcases le_or_gt t (1 / 4) with h4 | h4
  · rw [splitHalf_eq_zero (Or.inl h4), ramp_of_le (u := 1 / 4) (by norm_num) h4] at hA
    rw [splitHalf_eq_zero (Or.inl h4), ramp_of_le (u := 9 / 4) (by norm_num) (by linarith),
      ramp_of_le (u := 3 / 2) (by norm_num) (by linarith)] at hK
    have hy0 : y = 0 := pow_eq_zero_iff (n := 3) three_ne_zero |>.1 (by linarith)
    rw [hy0] at hA
    linarith
  rcases le_or_gt t (5 / 4) with h5 | h5
  · rw [ramp_of_le (u := 9 / 4) (by norm_num) (by linarith),
      ramp_of_le (u := 3 / 2) (by norm_num) (by linarith), splitHalf,
      ramp_of_le (u := 5 / 4) (by norm_num) h5] at hK
    rw [deriv_ramp_eq_zero (u := 5 / 4) (by norm_num) (Or.inl h5),
      deriv_ramp_eq_zero (u := 9 / 4) (by norm_num) (Or.inl (by linarith)),
      deriv_ramp_eq_zero (u := 3 / 2) (by norm_num) (Or.inl (by linarith))] at hD
    have hy0 : y ≤ 0 := by
      by_contra! hy'
      nlinarith [mul_pos hy' (mul_pos hy' hy'), m₀.1]
    rcases lt_or_ge t (3 / 4) with h3 | h3
    · have p := deriv_ramp_pos (u := 1 / 4) (v := 3 / 4) h4 h3
      nlinarith [mul_pos p hcy, mul_nonneg (mul_nonneg hc₀ p.le) (neg_nonneg.2 hy0)]
    · rw [ramp_of_ge (by norm_num) h3] at hK
      nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ y + 3 / 5 by linarith)]
  rw [deriv_ramp_eq_zero (u := 1 / 4) (by norm_num) (Or.inr (by linarith))] at hD
  have hneg : 0 < deriv (ramp (5 / 4) (7 / 4)) t * (1 - (1 - c) * y) +
      ((1 - c) * deriv (ramp (9 / 4) (11 / 4)) t + c * deriv (ramp (3 / 2) (11 / 4)) t) := by
    rcases lt_or_ge t (7 / 4) with h7 | h7
    · exact add_pos_of_pos_of_nonneg (mul_pos (deriv_ramp_pos h5 h7) hcy)
        (add_nonneg (mul_nonneg (sub_nonneg.2 hc₁) q₁) (mul_nonneg hc₀ q₂))
    refine add_pos_of_nonneg_of_pos (mul_nonneg p₁ hcy.le) ?_
    rcases hc₀.eq_or_lt with rfl | hc0
    · rw [splitHalf_eq_zero (Or.inr h7)] at hK hA
      rcases le_or_gt t (9 / 4) with h9 | h9
      · rw [ramp_of_le (u := 9 / 4) (by norm_num) h9] at hK
        have hy0 : y = 0 := pow_eq_zero_iff (n := 3) three_ne_zero |>.1 (by linarith)
        rw [hy0] at hA
        linarith
      · linarith [deriv_ramp_pos (u := 9 / 4) (v := 11 / 4) h9 h]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc₁) q₁)
        (mul_pos hc0 (deriv_ramp_pos (by linarith) h))
  nlinarith

theorem isCubicRegular_top (hc : c ∈ Icc (0 : ℝ) 1) : IsCubicRegular (topLin c) (topConst c) := by
  intro t y hA hK hD
  have dA : HasDerivAt (topLin c) _ t :=
    (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_ramp 3 4 t).const_mul 2)).const_mul (1 - c)).add
      (((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_ramp (1 / 4) (3 / 4) t).const_mul 2)).const_mul c)
  have dK : HasDerivAt (topConst c) _ t :=
    ((((hasDerivAt_ramp (9 / 4) (11 / 4) t).const_mul (1 - c)).add
      ((hasDerivAt_ramp (1 / 8) (11 / 4) t).const_mul c)).sub
        (hasDerivAt_ramp 3 4 t)).neg.div_const 2
  rw [dA.deriv, dK.deriv] at hD
  simp only [topLin, topConst] at hA hK
  obtain ⟨hc₀, hc₁⟩ := hc
  have m₂ := ramp_mem 3 4 t
  rcases le_or_gt (11 / 4) t with h | h
  · rw [ramp_of_ge (by norm_num) h, ramp_of_ge (by norm_num) h] at hK
    rw [ramp_of_ge (t := t) (u := 1 / 4) (by norm_num) (by linarith)] at hA
    refine fold_end_ne m₂ (y := y) (a := (1 - c) * (1 - 2 * ramp 3 4 t) - c) ?_
      (by linarith) (by linarith) ?_
    · rcases le_total (ramp 3 4 t) (1 / 2) with h' | h'
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
    · by_contra! hh
      rw [hh.2] at hh
      nlinarith [hh.1]
  rw [ramp_of_le (u := 3) (by norm_num) (by linarith)] at hA hK
  rw [deriv_ramp_eq_zero (u := 3) (by norm_num) (Or.inl (by linarith))] at hD
  have p₀ : 0 ≤ deriv (ramp (1 / 4) (3 / 4)) t := deriv_ramp_nonneg (by norm_num)
  have q₁ : 0 ≤ deriv (ramp (9 / 4) (11 / 4)) t := deriv_ramp_nonneg (by norm_num)
  have q₂ : 0 ≤ deriv (ramp (1 / 8) (11 / 4)) t := deriv_ramp_nonneg (by norm_num)
  have hy : 0 ≤ y := by
    have := mul_nonneg (sub_nonneg.2 hc₁) (ramp_mem (9 / 4) (11 / 4) t).1
    have := mul_nonneg hc₀ (ramp_mem (1 / 8) (11 / 4) t).1
    by_contra! hy
    nlinarith [mul_pos (neg_pos.2 hy) (mul_pos (neg_pos.2 hy) (neg_pos.2 hy))]
  have hneg : 0 < (1 - c) * deriv (ramp (9 / 4) (11 / 4)) t +
      c * deriv (ramp (1 / 8) (11 / 4)) t := by
    by_contra! hle
    have hK0 : (1 - c) * ramp (9 / 4) (11 / 4) t + c * ramp (1 / 8) (11 / 4) t = 0 ∧
        c * ramp (1 / 4) (3 / 4) t = 0 := by
      rcases hc₀.eq_or_lt with rfl | hc0
      · rcases le_or_gt t (9 / 4) with h9 | h9
        · simp [ramp_of_le (u := 9 / 4) (v := 11 / 4) (by norm_num) h9]
        · linarith [deriv_ramp_pos (u := 9 / 4) (v := 11 / 4) h9 h]
      · rcases le_or_gt t (1 / 8) with h8 | h8
        · rw [ramp_of_le (u := 9 / 4) (v := 11 / 4) (by norm_num) (by linarith),
            ramp_of_le (u := 1 / 8) (v := 11 / 4) (by norm_num) h8,
            ramp_of_le (u := 1 / 4) (v := 3 / 4) (by norm_num) (by linarith)]
          exact ⟨by ring, mul_zero c⟩
        · nlinarith [mul_pos hc0 (deriv_ramp_pos (u := 1 / 8) (v := 11 / 4) h8 h)]
    have hy0 : y = 0 := pow_eq_zero_iff (n := 3) three_ne_zero |>.1 (by linarith [hK0.1])
    rw [hy0] at hA
    linarith [hK0.2]
  nlinarith [mul_nonneg (mul_nonneg hc₀ p₀) hy]

theorem isCubicRegular_crit (hc : c ∈ Icc (0 : ℝ) 1) : IsCubicRegular critLin (critConst c) := by
  intro t y hA hK hD
  have dA : HasDerivAt critLin _ t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_ramp (1 / 4) (3 / 4) t).const_mul 2)
  have dK : HasDerivAt (critConst c) _ t :=
    (((hasDerivAt_splitHalf t).sub (((hasDerivAt_ramp (3 / 2) (11 / 4) t).sub
      (hasDerivAt_ramp 3 4 t)).div_const 2)).const_mul (1 - c)).add
      ((((hasDerivAt_ramp (1 / 8) (11 / 4) t).sub (hasDerivAt_ramp 3 4 t)).div_const 2).const_mul c)
  rw [dA.deriv, dK.deriv] at hD
  simp only [critLin, critConst, splitHalf] at hA hK
  obtain ⟨hc₀, hc₁⟩ := hc
  have ht : t < 3 / 4 := by
    by_contra! ht
    rw [ramp_of_ge (by norm_num) ht] at hA
    nlinarith
  rw [ramp_of_le (u := 3) (by norm_num) (by linarith),
    ramp_of_le (u := 5 / 4) (by norm_num) (by linarith),
    ramp_of_le (u := 3 / 2) (by norm_num) (by linarith)] at hK
  rw [deriv_ramp_eq_zero (u := 3) (by norm_num) (Or.inl (by linarith)),
    deriv_ramp_eq_zero (u := 5 / 4) (by norm_num) (Or.inl (by linarith)),
    deriv_ramp_eq_zero (u := 3 / 2) (by norm_num) (Or.inl (by linarith))] at hD
  have p₀ : 0 ≤ deriv (ramp (1 / 4) (3 / 4)) t := deriv_ramp_nonneg (by norm_num)
  have q₂ : 0 ≤ deriv (ramp (1 / 8) (11 / 4)) t := deriv_ramp_nonneg (by norm_num)
  have hy : y ≤ 0 := by
    have := mul_nonneg (sub_nonneg.2 hc₁) (ramp_mem (1 / 4) (3 / 4) t).1
    have := mul_nonneg hc₀ (ramp_mem (1 / 8) (11 / 4) t).1
    by_contra! hy
    nlinarith [mul_pos hy (mul_pos hy hy)]
  have hpos : 0 < (1 - c) * deriv (ramp (1 / 4) (3 / 4)) t +
      c * deriv (ramp (1 / 8) (11 / 4)) t := by
    by_contra! hle
    have n₀ := mul_nonneg (sub_nonneg.2 hc₁) p₀
    have n₁ := mul_nonneg hc₀ q₂
    have hK0 : ramp (1 / 4) (3 / 4) t = 0 ∧ c * ramp (1 / 8) (11 / 4) t = 0 := by
      rcases le_or_gt t (1 / 4) with h4 | h4
      · refine ⟨ramp_of_le (by norm_num) h4, ?_⟩
        rcases le_or_gt t (1 / 8) with h8 | h8
        · rw [ramp_of_le (by norm_num) h8, mul_zero]
        · rcases hc₀.eq_or_lt with rfl | hc0
          · rw [zero_mul]
          · nlinarith [mul_pos hc0 (deriv_ramp_pos (u := 1 / 8) (v := 11 / 4) h8 (by linarith))]
      · nlinarith [deriv_ramp_pos (u := 1 / 4) (v := 3 / 4) h4 ht,
          deriv_ramp_pos (u := 1 / 8) (v := 11 / 4) (t := t) (by linarith) (by linarith)]
    have hy0 : y = 0 := pow_eq_zero_iff (n := 3) three_ne_zero |>.1
      (by rw [hK0.1] at hK; linarith [hK0.2])
    rw [hy0, hK0.1] at hA
    linarith
  nlinarith [mul_nonneg p₀ (neg_nonneg.2 hy)]

end Curves

theorem bottomLin_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    bottomLin c t ∈ Icc (-1 : ℝ) 1 := by
  have h₀ := ramp_mem (1 / 4) (3 / 4) t
  have h₂ := ramp_mem 3 4 t
  have hS := splitHalf_mem t
  have h : 1 - splitHalf t - 2 * ramp 3 4 t ∈ Icc (-1 : ℝ) 1 := by
    rcases le_total t 3 with h | h
    · rw [ramp_of_le (u := 3) (by norm_num) h]
      constructor <;> linarith [hS.1, hS.2]
    · rw [splitHalf_eq_zero (Or.inr (by linarith))]
      constructor <;> linarith [h₂.1, h₂.2]
  exact (convex_Icc (-1 : ℝ) 1) h ⟨by linarith [h₀.2], by linarith [h₀.1]⟩
    (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel _ _)

theorem bottomConst_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    bottomConst c t ∈ Icc (-1 : ℝ) 1 := by
  have h₁ := ramp_mem (9 / 4) (11 / 4) t
  have h₂ := ramp_mem 3 4 t
  have h₃ := ramp_mem (3 / 2) (11 / 4) t
  have hS := splitHalf_mem t
  constructor <;> unfold bottomConst <;>
    nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, hS.1, hS.2, hc.1, hc.2]

theorem topLin_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (t : ℝ) : topLin c t ∈ Icc (-1 : ℝ) 1 := by
  have h₀ := ramp_mem (1 / 4) (3 / 4) t
  have h₂ := ramp_mem 3 4 t
  exact (convex_Icc (-1 : ℝ) 1)
    (⟨by linarith [h₂.2], by linarith [h₂.1]⟩ : 1 - 2 * ramp 3 4 t ∈ Icc (-1 : ℝ) 1)
    ⟨by linarith [h₀.2], by linarith [h₀.1]⟩ (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel _ _)

theorem topConst_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (t : ℝ) : topConst c t ∈ Icc (-1 : ℝ) 1 := by
  have h₁ := ramp_mem (9 / 4) (11 / 4) t
  have h₂ := ramp_mem 3 4 t
  have h₃ := ramp_mem (1 / 8) (11 / 4) t
  constructor <;> unfold topConst <;>
    nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, hc.1, hc.2]

theorem bottom_ends (c : ℝ) :
    (∀ t ≤ (1 / 8 : ℝ), bottomLin c t = 1 ∧ bottomConst c t = 0) ∧
      ∀ t, (5 : ℝ) - 1 / 8 ≤ t → bottomLin c t = -1 ∧ bottomConst c t = 0 := by
  refine ⟨fun t h ↦ ?_, fun t h ↦ ?_⟩
  · rw [bottomLin, bottomConst, splitHalf_eq_zero (Or.inl (by linarith)),
      ramp_of_le (u := 3) (by norm_num) (by linarith),
      ramp_of_le (u := 1 / 4) (by norm_num) (by linarith),
      ramp_of_le (u := 9 / 4) (by norm_num) (by linarith),
      ramp_of_le (u := 3 / 2) (by norm_num) (by linarith)]
    exact ⟨by ring, by ring⟩
  · rw [bottomLin, bottomConst, splitHalf_eq_zero (Or.inr (by linarith)),
      ramp_of_ge (v := 4) (by norm_num) (by linarith),
      ramp_of_ge (v := 3 / 4) (by norm_num) (by linarith),
      ramp_of_ge (u := 9 / 4) (by norm_num) (by linarith),
      ramp_of_ge (u := 3 / 2) (by norm_num) (by linarith)]
    exact ⟨by ring, by ring⟩

theorem top_ends (c : ℝ) :
    (∀ t ≤ (1 / 8 : ℝ), topLin c t = 1 ∧ topConst c t = 0) ∧
      ∀ t, (5 : ℝ) - 1 / 8 ≤ t → topLin c t = -1 ∧ topConst c t = 0 := by
  refine ⟨fun t h ↦ ?_, fun t h ↦ ?_⟩
  · rw [topLin, topConst, ramp_of_le (u := 3) (by norm_num) (by linarith),
      ramp_of_le (u := 1 / 4) (by norm_num) (by linarith),
      ramp_of_le (u := 9 / 4) (by norm_num) (by linarith),
      ramp_of_le (u := 1 / 8) (by norm_num) h]
    exact ⟨by ring, by ring⟩
  · rw [topLin, topConst, ramp_of_ge (v := 4) (by norm_num) (by linarith),
      ramp_of_ge (v := 3 / 4) (by norm_num) (by linarith),
      ramp_of_ge (u := 9 / 4) (by norm_num) (by linarith),
      ramp_of_ge (u := 1 / 8) (by norm_num) (by linarith)]
    exact ⟨by ring, by ring⟩

/-- The curves between the bottom of the saddle and that of the critical family. -/
def bottomBand (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : CubicBand 1 (-1) where
  linTerm := bottomLin c
  constTerm := bottomConst c
  length := 5
  length_nonneg := by norm_num
  contDiff_linTerm := contDiff_bottomLin c
  contDiff_constTerm := contDiff_bottomConst c
  regular := isCubicRegular_bottom hc
  linTerm_mem := bottomLin_mem hc
  constTerm_mem := bottomConst_mem hc
  before := (bottom_ends c).1
  after := (bottom_ends c).2

/-- The curves between the top of the saddle and that of the critical family. -/
def topBand (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : CubicBand 1 (-1) where
  linTerm := topLin c
  constTerm := topConst c
  length := 5
  length_nonneg := by norm_num
  contDiff_linTerm := contDiff_topLin c
  contDiff_constTerm := contDiff_topConst c
  regular := isCubicRegular_top hc
  linTerm_mem := topLin_mem hc
  constTerm_mem := topConst_mem hc
  before := (top_ends c).1
  after := (top_ends c).2

/-- The splitting of the two lower of three strands, followed by the fold of the upper two. -/
def splitFoldBand : CubicBand 1 (-1) := bottomBand 0 (left_mem_Icc.2 zero_le_one)

/-- Three strands followed by the fold of the upper two. -/
def straightFoldBand : CubicBand 1 (-1) := topBand 0 (left_mem_Icc.2 zero_le_one)

/-- Three straight strands of length `2`. -/
def straightBand : CubicBand 1 1 where
  linTerm _ := 1
  constTerm _ := 0
  length := 2
  length_nonneg := by norm_num
  contDiff_linTerm := contDiff_const
  contDiff_constTerm := contDiff_const
  regular t y h₁ h₂ := by
    have hy : y = 0 := pow_eq_zero_iff (n := 3) three_ne_zero |>.1 (by linarith)
    rw [hy] at h₁
    norm_num at h₁
  linTerm_mem _ := by norm_num
  constTerm_mem _ := by norm_num
  before _ _ := ⟨rfl, rfl⟩
  after _ _ := ⟨rfl, rfl⟩

theorem bottom_zero_eq {t : ℝ} (h : t ≤ 9 / 4) :
    bottomLin 0 t = 1 - splitHalf t ∧ bottomConst 0 t = splitHalf t := by
  rw [bottomLin, bottomConst, ramp_of_le (u := 3) (by norm_num) (by linarith),
    ramp_of_le (u := 9 / 4) (by norm_num) h]
  exact ⟨by ring, by ring⟩

/-- The splitting of the two lower of three strands. -/
def splitBand : CubicBand 1 1 where
  linTerm t := 1 - splitHalf t
  constTerm := splitHalf
  length := 2
  length_nonneg := by norm_num
  contDiff_linTerm := contDiff_const.sub contDiff_splitHalf
  contDiff_constTerm := contDiff_splitHalf
  regular t y h₁ h₂ := by
    rcases le_or_gt (7 / 4) t with h | h
    · simp only [splitHalf_eq_zero (Or.inr h)] at h₁ h₂
      have hy : y = 0 := pow_eq_zero_iff (n := 3) three_ne_zero |>.1 (by linarith)
      rw [hy] at h₁
      norm_num at h₁
    · have e₁ : bottomLin 0 =ᶠ[𝓝 t] fun r ↦ 1 - splitHalf r :=
        (eventually_lt_nhds (show t < 9 / 4 by linarith)).mono fun r hr ↦ (bottom_zero_eq hr.le).1
      have e₂ : bottomConst 0 =ᶠ[𝓝 t] splitHalf :=
        (eventually_lt_nhds (show t < 9 / 4 by linarith)).mono fun r hr ↦ (bottom_zero_eq hr.le).2
      rw [← e₁.deriv_eq, ← e₂.deriv_eq]
      exact isCubicRegular_bottom (left_mem_Icc.2 zero_le_one) t y
        (e₁.self_of_nhds.trans h₁) (e₂.self_of_nhds.trans h₂)
  linTerm_mem t := by constructor <;> linarith [(splitHalf_mem t).1, (splitHalf_mem t).2]
  constTerm_mem t := by constructor <;> linarith [(splitHalf_mem t).1, (splitHalf_mem t).2]
  before t ht := by simp [splitHalf_eq_zero (Or.inl (show t ≤ 1 / 4 by linarith))]
  after t ht := by simp [splitHalf_eq_zero (Or.inr (show 7 / 4 ≤ t by linarith))]

/-- The fold of the upper two of three strands. -/
def foldBand : CubicBand 1 (-1) where
  linTerm u := topLin 0 (u + 2)
  constTerm u := topConst 0 (u + 2)
  length := 3
  length_nonneg := by norm_num
  contDiff_linTerm := (contDiff_topLin 0).comp (contDiff_id.add contDiff_const)
  contDiff_constTerm := (contDiff_topConst 0).comp (contDiff_id.add contDiff_const)
  regular u y h₁ h₂ := by
    rw [deriv_comp_add_const, deriv_comp_add_const]
    exact isCubicRegular_top (left_mem_Icc.2 zero_le_one) (u + 2) y h₁ h₂
  linTerm_mem _ := topLin_mem (left_mem_Icc.2 zero_le_one) _
  constTerm_mem _ := topConst_mem (left_mem_Icc.2 zero_le_one) _
  before u hu := by
    rw [topLin, topConst, ramp_of_le (u := 3) (by norm_num) (by linarith),
      ramp_of_le (u := 9 / 4) (by norm_num) (by linarith)]
    exact ⟨by ring, by ring⟩
  after u hu := (top_ends 0).2 (u + 2) (by linarith)

/-- A cubic with small coefficients has the sign of `-y` far out. -/
theorem sign_cubic_eq {a k y : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hk : k ∈ Icc (-1 : ℝ) 1)
    (hy : 2 < |y|) : SignType.sign (-y ^ 3 + a * y + k) = SignType.sign (-y) := by
  rcases lt_abs.1 hy with hy | hy
  · have h : -y ^ 3 + a * y + k < 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (show 0 ≤ y by linarith), hk.2,
        mul_pos (show 0 < y - 2 by linarith) (show 0 < y by linarith)]
    rw [sign_neg h, sign_neg (show -y < 0 by linarith)]
  · have h : 0 < -y ^ 3 + a * y + k := by
      nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (show 0 ≤ -y by linarith), hk.1,
        mul_pos (show 0 < -y - 2 by linarith) (show 0 < -y by linarith)]
    rw [sign_pos h, sign_pos (show 0 < -y by linarith)]

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X Y : BordismPoints ε} {a : ε}

/-- The cubic of `C` lies below that of `B` in the strip between `-1` and `1`. -/
def CubicBand.IsBelow {p q : ℝ} (C B : CubicBand p q) : Prop :=
  ∀ t y, |y| < 1 → (C.linTerm t - B.linTerm t) * y + (C.constTerm t - B.constTerm t) ≤ 0

theorem CubicBand.IsBelow.mirror {p q : ℝ} {B C : CubicBand p q} (h : C.IsBelow B) :
    B.mirror.IsBelow C.mirror := fun t y hy ↦ by
  have := h t (-y) (by rwa [abs_neg])
  simp only [CubicBand.mirror]
  linarith

/-- The two families between bands one below the other are regular. -/
theorem CubicBand.IsBelow.regular {p q : ℝ} {B C : CubicBand p q} (h : C.IsBelow B) :
    IsRegularFunction (blendFn B.fn C.fn) ∧ IsRegularFunction (blendFn C.fn B.fn) :=
  ⟨isRegularFunction_blend_cubic B.contDiff_linTerm B.contDiff_constTerm C.contDiff_linTerm
      C.contDiff_constTerm B.regular C.regular
      (fun t ↦ ⟨(B.linTerm_mem t).2, (C.linTerm_mem t).2⟩) (Or.inr h),
    isRegularFunction_blend_cubic C.contDiff_linTerm C.contDiff_constTerm B.contDiff_linTerm
      B.contDiff_constTerm C.regular B.regular
      (fun t ↦ ⟨(C.linTerm_mem t).2, (B.linTerm_mem t).2⟩)
      (Or.inl fun t y hy ↦ by linarith [h t y hy])⟩

/-- Families of cubics whose differences have one sign in the strip and whose combined ends are
regular give conjugate cells, in both directions. -/
theorem CubicBand.isConj_blend {p q : ℝ} {B C B' C' : CubicBand p q}
    (hX : IsLineEnd X (cubicEnd p) a) (hY : IsLineEnd Y (cubicEnd q) a)
    (hends : ∀ c ∈ Icc (0 : ℝ) 1,
      IsCubicRegular (fun t ↦ (1 - c) * B.linTerm t + c * B'.linTerm t)
          (fun t ↦ (1 - c) * B.constTerm t + c * B'.constTerm t) ∧
        IsCubicRegular (fun t ↦ (1 - c) * C.linTerm t + c * C'.linTerm t)
          (fun t ↦ (1 - c) * C.constTerm t + c * C'.constTerm t))
    (h : C.IsBelow B) (h' : C'.IsBelow B') :
    TwoCell.IsConj (X := X) (Y := Y) (K := B.profile.bordism hX hY) (L := C.profile.bordism hX hY)
        (K' := B'.profile.bordism hX hY) (L' := C'.profile.bordism hX hY)
        (TwoCell.mk ((B.blend C h.regular.1).bordism hX hY))
        (TwoCell.mk ((B'.blend C' h'.regular.1).bordism hX hY)) ∧
      TwoCell.IsConj (X := X) (Y := Y) (K := C.profile.bordism hX hY)
        (L := B.profile.bordism hX hY) (K' := C'.profile.bordism hX hY)
        (L' := B'.profile.bordism hX hY)
        (TwoCell.mk ((C.blend B h.regular.2).bordism hX hY))
        (TwoCell.mk ((C'.blend B' h'.regular.2).bordism hX hY)) := by
  suffices key : ∀ {B C B' C' : CubicBand p q} (h : IsRegularFunction (blendFn B.fn C.fn))
      (h' : IsRegularFunction (blendFn B'.fn C'.fn)),
      (∀ c ∈ Icc (0 : ℝ) 1,
        IsCubicRegular (fun t ↦ (1 - c) * B.linTerm t + c * B'.linTerm t)
            (fun t ↦ (1 - c) * B.constTerm t + c * B'.constTerm t) ∧
          IsCubicRegular (fun t ↦ (1 - c) * C.linTerm t + c * C'.linTerm t)
            (fun t ↦ (1 - c) * C.constTerm t + c * C'.constTerm t)) →
      (C.IsBelow B ∧ C'.IsBelow B') ∨ (B.IsBelow C ∧ B'.IsBelow C') →
      TwoCell.IsConj (X := X) (Y := Y) (K := B.profile.bordism hX hY)
        (L := C.profile.bordism hX hY) (K' := B'.profile.bordism hX hY)
        (L' := C'.profile.bordism hX hY) (TwoCell.mk ((B.blend C h).bordism hX hY))
        (TwoCell.mk ((B'.blend C' h').bordism hX hY)) from
    ⟨key _ _ hends (Or.inl ⟨h, h'⟩),
      key _ _ (fun c hc ↦ (hends c hc).symm) (Or.inr ⟨h, h'⟩)⟩
  clear! B C B' C'
  intro B C B' C' h h' hends hΔ
  have hsign : ∃ R : ℝ, ∀ x : ℝ × ℝ × ℝ, R < |x.2.1| ∨ R < |x.2.2| →
      SignType.sign ((B.blend C h).fn x) = SignType.sign ((B'.blend C' h').fn x) := by
    refine ⟨max 2 (max (max B.length C.length) (max B'.length C'.length)), fun x hx ↦ ?_⟩
    obtain ⟨s, t, y⟩ := x
    simp only [CubicBand.blend, blendFn, CubicBand.fn, cubicFn]
    set m := max 2 (max (max B.length C.length) (max B'.length C'.length))
    rcases hx with hx | hx
    · have hm : 2 ≤ m ∧ B.length ≤ m ∧ C.length ≤ m ∧ B'.length ≤ m ∧ C'.length ≤ m :=
        ⟨le_max_left _ _, by simp [m], by simp [m], by simp [m], by simp [m]⟩
      rcases lt_abs.1 hx with ht | ht
      · simp only at ht
        simp [(B.after t (by linarith)).1, (B.after t (by linarith)).2,
          (C.after t (by linarith)).1, (C.after t (by linarith)).2,
          (B'.after t (by linarith)).1, (B'.after t (by linarith)).2,
          (C'.after t (by linarith)).1, (C'.after t (by linarith)).2]
      · simp only at ht
        simp [(B.before t (by linarith)).1, (B.before t (by linarith)).2,
          (C.before t (by linarith)).1, (C.before t (by linarith)).2,
          (B'.before t (by linarith)).1, (B'.before t (by linarith)).2,
          (C'.before t (by linarith)).1, (C'.before t (by linarith)).2]
    · have hy : 2 < |y| := (le_max_left _ _).trans_lt hx
      have key : ∀ (D E : CubicBand p q), SignType.sign ((1 - smoothTransition s) *
          (-y ^ 3 + D.linTerm t * y + D.constTerm t) + smoothTransition s *
          (-y ^ 3 + E.linTerm t * y + E.constTerm t)) = SignType.sign (-y) := fun D E ↦ by
        rw [show (1 - smoothTransition s) * (-y ^ 3 + D.linTerm t * y + D.constTerm t) +
            smoothTransition s * (-y ^ 3 + E.linTerm t * y + E.constTerm t) = -y ^ 3 +
            ((1 - smoothTransition s) * D.linTerm t + smoothTransition s * E.linTerm t) * y +
            ((1 - smoothTransition s) * D.constTerm t + smoothTransition s * E.constTerm t) by ring]
        exact sign_cubic_eq
          ((convex_Icc (-1 : ℝ) 1) (D.linTerm_mem t) (E.linTerm_mem t)
            (sub_nonneg.2 (smoothTransition.le_one s)) (smoothTransition.nonneg s)
            (sub_add_cancel _ _))
          ((convex_Icc (-1 : ℝ) 1) (D.constTerm_mem t) (E.constTerm_mem t)
            (sub_nonneg.2 (smoothTransition.le_one s)) (smoothTransition.nonneg s)
            (sub_add_cancel _ _)) hy
      rw [key B C, key B' C']
  have hreg : ∀ c ∈ Icc (0 : ℝ) 1,
      IsRegularFunction fun x ↦ (1 - c) * (B.blend C h).fn x + c * (B'.blend C' h').fn x := by
    intro c hc
    show IsRegularFunction fun x ↦ (1 - c) * blendFn B.fn C.fn x + c * blendFn B'.fn C'.fn x
    rw [blendFn_combination, cubicFn_combination, cubicFn_combination]
    refine isRegularFunction_blend_cubic
      ((contDiff_const.mul B.contDiff_linTerm).add (contDiff_const.mul B'.contDiff_linTerm))
      ((contDiff_const.mul B.contDiff_constTerm).add (contDiff_const.mul B'.contDiff_constTerm))
      ((contDiff_const.mul C.contDiff_linTerm).add (contDiff_const.mul C'.contDiff_linTerm))
      ((contDiff_const.mul C.contDiff_constTerm).add (contDiff_const.mul C'.contDiff_constTerm))
      (hends c hc).1 (hends c hc).2 (fun t ↦ ?_)
      (hΔ.symm.imp (fun hΔ t y hy ↦ ?_) fun hΔ t y hy ↦ ?_)
    · exact ⟨((convex_Icc (-1 : ℝ) 1) (B.linTerm_mem t) (B'.linTerm_mem t) (sub_nonneg.2 hc.2)
          hc.1 (sub_add_cancel _ _)).2, ((convex_Icc (-1 : ℝ) 1) (C.linTerm_mem t)
          (C'.linTerm_mem t) (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel _ _)).2⟩
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc.2) (hΔ.1 t y hy),
        mul_nonpos_of_nonneg_of_nonpos hc.1 (hΔ.2 t y hy)]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc.2) (hΔ.1 t y hy),
        mul_nonpos_of_nonneg_of_nonpos hc.1 (hΔ.2 t y hy)]
  obtain ⟨φ, ψ, R, hφ, hψ, hA⟩ := (B.blend C h).exists_along_of_interpolation (B'.blend C' h')
    hX hY ⟨1, fun s x ↦ ⟨fun hs ↦ by
      simp [CubicBand.blend, blendFn, CubicBand.profile,
        smoothTransition.zero_of_nonpos (show s ≤ 0 by linarith)], fun hs ↦ by
      simp [CubicBand.blend, blendFn, CubicBand.profile,
        smoothTransition.one_of_one_le hs.le]⟩⟩
    hsign hreg
  exact TwoCell.isConj_of_along ⟨R, fun z hz hR ↦ by rw [hφ z hz hR]⟩
      ⟨R, fun z hz hR ↦ by rw [hψ z hz hR]⟩ hA

theorem saddle_diff_nonpos {t y : ℝ} (hy : |y| < 1) :
    (topLin 0 t - bottomLin 0 t) * y + (topConst 0 t - bottomConst 0 t) ≤ 0 ∧
      (topLin 1 t - bottomLin 1 t) * y + (topConst 1 t - bottomConst 1 t) ≤ 0 := by
  have hS := (splitHalf_mem t).1
  refine ⟨?_, ?_⟩
  · rw [show (topLin 0 t - bottomLin 0 t) * y + (topConst 0 t - bottomConst 0 t) =
        -(splitHalf t * (1 - y)) by simp [topLin, bottomLin, topConst, bottomConst]; ring]
    exact neg_nonpos.2 (mul_nonneg hS (by linarith [(abs_lt.1 hy).2]))
  · rw [show (topLin 1 t - bottomLin 1 t) * y + (topConst 1 t - bottomConst 1 t) =
        -splitHalf t + (ramp (3 / 2) (11 / 4) t - ramp (1 / 8) (11 / 4) t) / 2 by
          simp [topLin, bottomLin, topConst, bottomConst]; ring]
    have := ramp_le_ramp (t := t) (show (3 : ℝ) / 2 < 11 / 4 by norm_num)
      (show (1 : ℝ) / 8 < 11 / 4 by norm_num) (by norm_num) le_rfl
    linarith

theorem isBelow_straightFold : straightFoldBand.IsBelow splitFoldBand :=
  fun _ _ hy ↦ (saddle_diff_nonpos hy).1

/-- A saddle on the lower strands followed by the upper fold is conjugate to the reflection of the
opposite saddle, in both directions. -/
theorem isConj_mergeFold (hX : IsLineEnd X (cubicEnd 1) a) (hY : IsLineEnd Y (cubicEnd (-1)) a) :
    TwoCell.IsConj (X := X) (Y := Y) (K := splitFoldBand.profile.bordism hX hY)
        (L := straightFoldBand.profile.bordism hX hY)
        (K' := straightFoldBand.mirror.profile.bordism hX hY)
        (L' := splitFoldBand.mirror.profile.bordism hX hY)
        (TwoCell.mk ((splitFoldBand.blend straightFoldBand
          isBelow_straightFold.regular.1).bordism hX hY))
        (TwoCell.mk ((straightFoldBand.mirror.blend splitFoldBand.mirror
          isBelow_straightFold.mirror.regular.1).bordism hX hY)) ∧
      TwoCell.IsConj (X := X) (Y := Y) (K := straightFoldBand.profile.bordism hX hY)
        (L := splitFoldBand.profile.bordism hX hY)
        (K' := splitFoldBand.mirror.profile.bordism hX hY)
        (L' := straightFoldBand.mirror.profile.bordism hX hY)
        (TwoCell.mk ((straightFoldBand.blend splitFoldBand
          isBelow_straightFold.regular.2).bordism hX hY))
        (TwoCell.mk ((splitFoldBand.mirror.blend straightFoldBand.mirror
          isBelow_straightFold.mirror.regular.2).bordism hX hY)) := by
  set b := bottomBand 1 (right_mem_Icc.2 zero_le_one)
  set d := topBand 1 (right_mem_Icc.2 zero_le_one)
  have eb : ∀ (c t : ℝ), (1 - c) * bottomLin 0 t + c * bottomLin 1 t = bottomLin c t ∧
      (1 - c) * bottomConst 0 t + c * bottomConst 1 t = bottomConst c t ∧
      (1 - c) * topLin 0 t + c * topLin 1 t = topLin c t ∧
      (1 - c) * topConst 0 t + c * topConst 1 t = topConst c t ∧
      (1 - c) * bottomLin 1 t + c * topLin 1 t = critLin t ∧
      (1 - c) * topLin 1 t + c * bottomLin 1 t = critLin t ∧
      (1 - c) * bottomConst 1 t + c * -topConst 1 t = critConst c t ∧
      (1 - c) * topConst 1 t + c * -bottomConst 1 t = -critConst (1 - c) t := fun c t ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [bottomLin, bottomConst, topLin, topConst, critLin, critConst]; try ring)
  have Δ₁ : d.IsBelow b := fun _ _ hy ↦ (saddle_diff_nonpos hy).2
  have i := CubicBand.isConj_blend hX hY (fun c hc ↦ ?i') isBelow_straightFold Δ₁
  have j := CubicBand.isConj_blend hX hY (fun c hc ↦ ?j') Δ₁ Δ₁.mirror
  have k := CubicBand.isConj_blend hX hY (fun c hc ↦ ?k') Δ₁.mirror isBelow_straightFold.mirror
  · exact ⟨i.1.trans (j.1.trans k.1), i.2.trans (j.2.trans k.2)⟩
  case i' =>
    convert And.intro (isCubicRegular_bottom hc) (isCubicRegular_top hc) using 2 <;> funext t
    exacts [(eb c t).1, (eb c t).2.1, (eb c t).2.2.1, (eb c t).2.2.2.1]
  case j' =>
    convert And.intro (isCubicRegular_crit hc) (isCubicRegular_crit
      (show 1 - c ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hc.2], by linarith [hc.1]⟩)).neg using 2 <;>
      funext t
    exacts [(eb c t).2.2.2.2.1, (eb c t).2.2.2.2.2.2.1, (eb c t).2.2.2.2.2.1,
      (eb c t).2.2.2.2.2.2.2]
  case k' =>
    have hc' : 1 - c ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
    convert And.intro (isCubicRegular_top hc').neg (isCubicRegular_bottom hc').neg using 2 <;>
      funext t
    all_goals
      obtain ⟨e₁, e₂, e₃, e₄, -⟩ := eb (1 - c) t
      simp only [CubicBand.mirror, b, d, topBand, bottomBand, splitFoldBand, straightFoldBand]
      linarith

end Canon.Bord2
