import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CrossingTurn.Angles
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceOrientation

/-!
# A full turn at the crossing of a figure eight changes the crossing

Turned once around the axis along the box, the two strands of one crossing in a narrow box are
those of the other crossing with framings that make one more turn each. So the turn carries the
figure eight with one crossing to `A⁶` times the one with the other crossing.

## Main results

* `Canon.Skein.TwicePuncturedDisc.CrossingTurn.mk_turnedLink`
* `Canon.Skein.TwicePuncturedDisc.CrossingTurn.isIsotopic_flatEight`
-/

noncomputable section

open Real Set Module
open scoped ContDiff Manifold

namespace Canon.Skein.TwicePuncturedDisc.CrossingTurn

open Closure
open LineKink (oneTurn contDiff_oneTurn oneTurn_of_le oneTurn_of_ge signum_neg)

variable {across : Bool} {k : ℝ}

variable (across k) in
/-- The point at stage `u` of the turned crossing over the parameter `t`. -/
def stagePoint (u t : ℝ) : (ℝ × ℝ) × ℝ :=
  (eightPoint t + (stageOffset across k u (sn t) (cn t) - offset across (sn t) (cn t)) •
      axisVector across,
    1 / 2 + stageExcess across k u (sn t) (cn t) / k)

variable (across k) in
/-- The framing of the turned crossing: the turned vertical vector. -/
def turnedFrame (t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((k * turnSin across (sn t) (cn t)) • axisVector across, turnCos across (sn t) (cn t))

lemma eightPoint_eq (t : ℝ) : eightPoint t = (3 * sn t, 2 * sn t * cn t) := by
  simp [eightPoint, sn, cn, sin_two_mul]

lemma hasDerivAt_eight (t : ℝ) : HasDerivAt eightPoint
    (6 * π * cn t, 4 * π * (cn t ^ 2 - sn t ^ 2)) t := by
  refine (hasDerivAt_eightPoint t).congr_deriv (Prod.ext ?_ ?_)
  · simp only [cn]; ring
  · simp only [cn, sn, cos_two_mul']; ring

lemma offsetOf_eight (t : ℝ) :
    offsetOf across (eightPoint t) = offset across (sn t) (cn t) := by
  cases across <;> simp [offsetOf, offset, eightPoint_eq]

lemma alongOf_eight (t : ℝ) : alongOf across (eightPoint t) = along across (sn t) (cn t) := by
  cases across <;> simp [alongOf, along, eightPoint_eq]

lemma coordinates_shift (v : ℝ × ℝ) (x : ℝ) :
    offsetOf across (v + x • axisVector across) = offsetOf across v + x ∧
      alongOf across (v + x • axisVector across) = alongOf across v := by
  cases across <;> simp [offsetOf, alongOf, axisVector]

lemma offsetOf_stagePoint (u t : ℝ) :
    offsetOf across (stagePoint across k u t).1 = stageOffset across k u (sn t) (cn t) ∧
      alongOf across (stagePoint across k u t).1 = along across (sn t) (cn t) := by
  obtain ⟨h1, h2⟩ := coordinates_shift (across := across) (eightPoint t)
    (stageOffset across k u (sn t) (cn t) - offset across (sn t) (cn t))
  exact ⟨h1.trans (by rw [offsetOf_eight]; ring), h2.trans (alongOf_eight t)⟩

/-- Inside the box the strands are close to its middle. -/
lemma stage_sq_le (hk : k ∈ Icc (1 / 4 : ℝ) 1) (u : ℝ) {t : ℝ}
    (hS : 10000 * sn t ^ 2 ≤ 4) :
    stageOffset across k u (sn t) (cn t) ^ 2 + stageExcess across k u (sn t) (cn t) ^ 2 ≤
      1 / 240 := by
  rw [stage_sq]
  have hcs := sn_sq_add_cn_sq t
  have hC : cn t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sn t)]
  have hr := rise_mem (sn t)
  have h1 : offset across (sn t) (cn t) ^ 2 ≤ 9 / 2500 := by
    cases across <;> simp only [offset] <;> simp <;> nlinarith
  have h2 : (k * excess (crossingSign across) (sn t) (cn t)) ^ 2 ≤ 1 / 2500 := by
    rw [excess, show (k * (crossingSign across * rise (sn t) * cn t / 50)) ^ 2 =
      k ^ 2 * crossingSign across ^ 2 * rise (sn t) ^ 2 * cn t ^ 2 / 2500 by ring,
      crossingSign_sq, mul_one]
    have hk2 : k ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hk.1]) hk.2
    have hr2 : rise (sn t) ^ 2 ≤ 1 := pow_le_one₀ hr.1 hr.2
    have := mul_le_mul (mul_le_mul hk2 hr2 (sq_nonneg _) zero_le_one) hC (sq_nonneg _)
      (by norm_num)
    linarith
  linarith

/-- The coordinates along the strands tell the sines apart up to sign. -/
lemma sq_eq_of_along {S C S' C' : ℝ} (h : S ^ 2 + C ^ 2 = 1) (h' : S' ^ 2 + C' ^ 2 = 1)
    (hS : S ^ 2 ≤ 1 / 4) (hS' : S' ^ 2 ≤ 1 / 4)
    (e : along across S' C' = along across S C) : S' ^ 2 = S ^ 2 := by
  cases across
  · simp only [along, Bool.false_eq_true, if_false] at e
    rw [show S' = S by linarith]
  · simp only [along, if_true] at e
    have h2 : (S' ^ 2 - S ^ 2) * (1 - S' ^ 2 - S ^ 2) = 0 := by
      have := congrArg (· ^ 2) e
      simp only [mul_pow] at this
      linear_combination this / 4 - S' ^ 2 * h' + S ^ 2 * h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (by linarith))

/-- The turned crossing has no double points. -/
lemma stagePoint_injective (hk : k ∈ Icc (1 / 4 : ℝ) 1) {u s t : ℝ}
    (e : stagePoint across k u s = stagePoint across k u t) : ∃ n : ℤ, t = s + n := by
  have hk0 : 0 < k := by linarith [hk.1]
  have hσ := congrArg (fun p : (ℝ × ℝ) × ℝ => alongOf across p.1) e
  have hX := congrArg (fun p : (ℝ × ℝ) × ℝ => offsetOf across p.1) e
  have hZ := congrArg Prod.snd e
  simp only [(offsetOf_stagePoint _ _).1, (offsetOf_stagePoint _ _).2] at hσ hX
  simp only [stagePoint, add_right_inj, div_left_inj' hk0.ne'] at hZ
  have cs := sn_sq_add_cn_sq s
  have ct := sn_sq_add_cn_sq t
  suffices sn s = sn t ∧ cn s = cn t from exists_eq_add_int this.1 this.2
  by_cases hout : 4 ≤ 10000 * sn s ^ 2 ∧ 4 ≤ 10000 * sn t ^ 2
  · rw [(outside_box hout.1).1, (outside_box hout.2).1] at hX
    have hne : sn s ≠ 0 := fun h0 => by simp [h0] at hout; norm_num at hout
    cases across <;> simp only [offset, along, Bool.false_eq_true, if_false, if_true] at hX hσ
    · have hs : sn s = sn t := by linarith
      exact ⟨hs, mul_left_cancel₀ hne (by rw [← hs] at hX; linarith)⟩
    · have hs : sn s = sn t := by linarith
      exact ⟨hs, mul_left_cancel₀ hne (by rw [← hs] at hσ; linarith)⟩
  have key : ∀ {s t : ℝ}, 10000 * sn s ^ 2 ≤ 4 →
      along across (sn s) (cn s) = along across (sn t) (cn t) →
      stageOffset across k u (sn s) (cn s) = stageOffset across k u (sn t) (cn t) →
      sn t ^ 2 = sn s ^ 2 := fun {s t} hs hσ hX => by
    refine sq_eq_of_along (sn_sq_add_cn_sq s) (sn_sq_add_cn_sq t) (by linarith) ?_ hσ.symm
    rcases le_or_gt (10000 * sn t ^ 2) 4 with ht | ht
    · linarith
    cases across
    · simp only [along, Bool.false_eq_true, if_false] at hσ
      rw [show sn t = sn s by linarith]
      linarith
    · have := stage_sq_le (across := true) hk u hs
      rw [hX, (outside_box ht.le).1] at this
      simp [offset] at this
      nlinarith
  have hin : 10000 * sn s ^ 2 ≤ 4 ∧ sn t ^ 2 = sn s ^ 2 := by
    rcases le_or_gt (10000 * sn s ^ 2) 4 with hs | hs
    · exact ⟨hs, key hs hσ hX⟩
    · have ht : 10000 * sn t ^ 2 ≤ 4 := by
        by_contra hn
        exact hout ⟨hs.le, (not_le.1 hn).le⟩
      have := key ht hσ.symm hX.symm
      exact ⟨by rw [this]; exact ht, this.symm⟩
  obtain ⟨hs, hsq⟩ := hin
  have hC : cn t ^ 2 = cn s ^ 2 := by linarith
  have hCs : cn s ≠ 0 := fun h0 => by rw [h0] at cs; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hC with hc | hc
  · refine ⟨?_, hc.symm⟩
    cases across <;> simp only [along, Bool.false_eq_true, if_false, if_true] at hσ
    · linarith
    · rw [hc] at hσ
      exact mul_right_cancel₀ hCs (by linarith)
  · exfalso
    have hop : offset across (sn t) (cn t) = -offset across (sn s) (cn s) := by
      cases across <;> simp only [along, Bool.false_eq_true, if_false, if_true] at hσ <;>
        simp only [offset, Bool.false_eq_true, if_false, if_true]
      · rw [hc, show sn t = sn s by linarith]; ring
      · have : sn t = -sn s := mul_right_cancel₀ hCs (by rw [hc] at hσ; linarith)
        rw [this]; ring
    obtain ⟨a1, a2⟩ := stage_antipode across k (u := u) hsq hc hσ.symm hop
    have hr := radicand_pos (across := across) hk0.ne' cs
    rw [farStep_eq_zero hs, add_zero, ← stage_sq across k u,
      show stageOffset across k u (sn s) (cn s) = 0 by linarith,
      show stageExcess across k u (sn s) (cn s) = 0 by linarith] at hr
    simp at hr

lemma contDiff_oneTurn_arcsin (c : ℝ) (hc : 2 ≤ c) :
    ContDiff ℝ ∞ fun x => oneTurn (arcsin x * c) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge |x| 1 with hx | hx
  · obtain ⟨h1, h2⟩ := abs_lt.1 hx
    exact contDiff_oneTurn.contDiffAt.comp x
      (((contDiffOn_arcsin.contDiffAt (by
        refine (Set.toFinite _).isClosed.isOpen_compl.mem_nhds ?_
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨h1.ne', h2.ne⟩)).mul contDiffAt_const))
  · have hev : ∀ᶠ y in nhds x, 1 / 2 < |y| := (continuous_abs.tendsto x).eventually_const_lt
      (by linarith)
    rcases le_abs.1 hx with hx' | hx'
    · refine (contDiffAt_const (c := 2 * π)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds (show (1 / 2 : ℝ) < x by linarith)] with y hy
      refine oneTurn_of_ge ?_
      have h1 : 1 / 2 ≤ |arcsin (min y 1)| :=
        le_trans (by rw [abs_of_pos (lt_min (by linarith) one_pos)]; exact le_min hy.le
                       (by norm_num))
          (abs_le_abs_arcsin (abs_le.2 ⟨by linarith [lt_min (show (0:ℝ) < y by linarith) one_pos],
            min_le_right _ _⟩))
      rw [abs_of_nonneg (arcsin_nonneg.2 (le_min (by linarith) zero_le_one))] at h1
      have := monotone_arcsin (min_le_left y 1)
      nlinarith
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds (show x < -(1 / 2 : ℝ) by linarith)] with y hy
      refine oneTurn_of_le ?_
      have h0 : (0 : ℝ) < min (-y) 1 := lt_min (by linarith) one_pos
      have h1 : 1 / 2 ≤ |arcsin (min (-y) 1)| :=
        le_trans (by rw [abs_of_pos h0]; exact le_min (by linarith) (by norm_num))
          (abs_le_abs_arcsin (abs_le.2 ⟨by linarith, min_le_right _ _⟩))
      rw [abs_of_nonneg (arcsin_nonneg.2 h0.le)] at h1
      have := monotone_arcsin (min_le_left (-y) 1)
      rw [arcsin_neg] at this
      nlinarith

lemma contDiff_turnOf : ContDiff ℝ ∞ (turnOf across) := by
  have hπ := pi_lt_d4
  cases across
  · have e : turnOf false = fun x => oneTurn (arcsin (x / 3) * (1000 / (2 * π))) :=
      funext fun x => by simp [turnOf, mul_div_assoc]
    rw [e]
    exact (contDiff_oneTurn_arcsin _ (by rw [le_div_iff₀ (by positivity)]; linarith)).comp
      (contDiff_id.div_const (3 : ℝ))
  · have e : turnOf true = fun x => oneTurn (arcsin x * (1000 / (4 * π))) :=
      funext fun x => by simp [turnOf, mul_div_assoc]
    rw [e]
    exact contDiff_oneTurn_arcsin _ (by rw [le_div_iff₀ (by positivity)]; linarith)

lemma contDiff_stagePoint (hk : 0 < k) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => stagePoint across k p.1 p.2 := by
  have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ => sn p.2 := contDiff_sn.comp contDiff_snd
  have hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => cn p.2 := contDiff_cn.comp contDiff_snd
  have hcut : ∀ a b : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      smoothTransition ((a * sn p.2 ^ 2 - b) / 3) := fun a b =>
    smoothTransition.contDiff.comp (((contDiff_const.mul (hS.pow 2)).sub
      contDiff_const).div_const 3)
  have hfar : ContDiff ℝ ∞ fun p : ℝ × ℝ => farStep (sn p.2) :=
    smoothTransition.contDiff.comp (((hS.pow 2).sub contDiff_const).div_const _)
  have hrise : ContDiff ℝ ∞ fun p : ℝ × ℝ => rise (sn p.2) :=
    contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_const.mul (hS.pow 2)))
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => along across (sn p.2) (cn p.2) := by
    cases across <;> simp only [along] <;> simp <;> fun_prop
  have hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => offset across (sn p.2) (cn p.2) := by
    cases across <;> simp only [offset] <;> simp <;> fun_prop
  have hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => excess (crossingSign across) (sn p.2) (cn p.2) := by
    unfold excess; fun_prop
  have hrad : ∀ p : ℝ × ℝ, cn p.2 ^ 2 * (offset across (sn p.2) (cn p.2) ^ 2 +
      (k * excess (crossingSign across) (sn p.2) (cn p.2)) ^ 2) + farStep (sn p.2) ≠ 0 :=
    fun p => (radicand_pos hk.ne' (sn_sq_add_cn_sq p.2)).ne'
  have hden : ∀ p : ℝ × ℝ, √(cn p.2 ^ 2 * (offset across (sn p.2) (cn p.2) ^ 2 +
      (k * excess (crossingSign across) (sn p.2) (cn p.2)) ^ 2) + farStep (sn p.2)) +
      crossingSign across * cn p.2 * (k * excess (crossingSign across) (sn p.2) (cn p.2)) ≠ 0 := by
    intro p
    have h1 := sqrt_pos.2 (radicand_pos (across := across) hk.ne' (sn_sq_add_cn_sq p.2))
    linarith [signed_excess_nonneg (across := across) hk.le (sn p.2) (cn p.2)]
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => doubleAngle across k (sn p.2) (cn p.2) :=
    contDiff_const.mul (contDiff_arctan.comp ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      crossingSign across * cn p.2 * offset across (sn p.2) (cn p.2)).div
      (((((hC.pow 2).mul ((hX.pow 2).add ((contDiff_const.mul hE).pow 2))).add hfar).sqrt
        hrad).add ((contDiff_const.mul hC).mul (contDiff_const.mul hE))) hden))
  have hbox : ContDiff ℝ ∞ fun p : ℝ × ℝ => boxCut (sn p.2) := contDiff_const.sub (hcut _ _)
  have hβ := (contDiff_turnOf (across := across)).comp hσ
  have hang : ContDiff ℝ ∞ fun p : ℝ × ℝ => stageAngle across k p.1 (sn p.2) (cn p.2) :=
    ((contDiff_const.sub contDiff_fst).mul hbox).mul ((hβ.sub contDiff_const).sub hφ)
  refine ContDiff.prodMk ?_ (contDiff_const.add (ContDiff.div_const ?_ k))
  · refine (((by unfold eightPoint; fun_prop : ContDiff ℝ ∞ eightPoint).comp contDiff_snd)).add
                   (ContDiff.smul (ContDiff.sub ?_ hX)
      contDiff_const)
    exact (hX.mul hang.cos).add ((contDiff_const.mul hE).mul hang.sin)
  · exact ((contDiff_const.mul hE).mul hang.cos).sub (hX.mul hang.sin)

end Canon.Skein.TwicePuncturedDisc.CrossingTurn

end
