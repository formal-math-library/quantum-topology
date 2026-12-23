import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Curves
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# The kink and its smoothings agree with the local models in the cube

Inside the cube the kink is the model of a crossing and its two smoothings are the two models of
smoothings; outside the cube the three have the same points.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.Skein.LineKink

open Closure (pt pt_eq_iff pt_mem_modelBox abs_lt_two_of_mem_modelBox exists_pt)

/-- The kink in space. -/
def kinkPt (τ : ℝ) : EuclideanSpace ℝ (Fin 3) := pt (kinkU τ) (kinkW τ) (kinkZ τ)

/-- The smoothing into one line. -/
def smoothPt (τ : ℝ) : EuclideanSpace ℝ (Fin 3) := pt (kinkU τ) (smoothedW τ) 0

/-- The line of the smoothing into a line and an oval. -/
def ridgePt (p : ℝ) : EuclideanSpace ℝ (Fin 3) := pt (stop (smoothingWidth p)) p 0

/-- The oval of the smoothing into a line and an oval. -/
def ovalPt (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := pt (ovalU θ) (4 * sin θ) 0

lemma pt_mem_modelBox_of_abs {u w z : ℝ} (h : |u| + |w| < 2) (hz : |z| < 1) :
    pt u w z ∈ modelBox :=
  pt_mem_modelBox.2 ⟨(abs_add_le _ _).trans_lt h, (abs_sub _ _).trans_lt (by linarith), hz⟩

lemma abs_kinkZ_lt (τ : ℝ) : |kinkZ τ| < 1 := by
  have h1 := smoothTransition.nonneg (-τ)
  have h2 := smoothTransition.le_one (-τ)
  have h3 := bend_nonneg (kinkU τ ^ 2)
  have h4 : bend (kinkU τ ^ 2) ≤ 1 / 16 :=
    div_le_div_of_nonneg_right (smoothTransition.le_one _) (by norm_num)
  rw [kinkZ, abs_of_nonneg (mul_nonneg h3 h1)]
  nlinarith

lemma abs_lt_half_of_bend {x : ℝ} (h : bend (x ^ 2) ≠ 0) : |x| < 1 / 2 := by
  by_contra hn
  refine h (bend_eq_zero ?_)
  nlinarith [sq_abs x, not_lt.1 hn]

lemma sqrt_smoothing_lt {x : ℝ} (h : |x| < 1 / 2) : √(x ^ 2 + 4 * bend (x ^ 2)) < 1 := by
  rw [Real.sqrt_lt' one_pos]
  have : bend (x ^ 2) ≤ 1 / 16 :=
    div_le_div_of_nonneg_right (smoothTransition.le_one _) (by norm_num)
  nlinarith [sq_abs x, abs_nonneg x]

/-- Near the crossing the kink follows the diagonals. -/
lemma kink_near {τ : ℝ} (hτ : 0 ≤ τ) (h : |kinkU τ| < 2) :
    2 * π / 3 < τ ∧ kinkW τ = -kinkU τ := by
  have hπ := pi_gt_three
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hP : kinkP τ < 3 := by
    by_contra hn
    rw [kinkU, stop_of_ge (not_lt.1 hn)] at h2
    norm_num at h2
  have hle : kinkP τ < 2 := by
    by_contra hn
    have := strictMonoOn_stop.monotoneOn (mem_Iic.2 (by norm_num : (2 : ℝ) ≤ 3)) hP.le (not_lt.1 hn)
    rw [stop_of_le le_rfl] at this
    exact absurd this (not_le.2 h2)
  have hU : kinkU τ = kinkP τ := stop_of_le hle.le
  have ht : 2 * π / 3 < τ := by
    by_contra hn
    have hm := strictMonoOn_kinkP.monotoneOn hτ (mem_Ici.2 (by positivity)) (not_lt.1 hn)
    have e : kinkW (2 * π / 3) = 4 * sin (2 * π / 3) :=
      kinkW_of_sq_le (by nlinarith [pi_lt_d2])
    rw [kinkP_of_two_pi_div_three_le le_rfl, e, show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub,
      sin_pi_div_three] at hm
    have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    linarith [hU ▸ h1]
  exact ⟨ht, by rw [hU, kinkP_of_two_pi_div_three_le ht.le, neg_neg]⟩

lemma exists_kink_near {v : ℝ} (h : |v| < 2) :
    ∃ τ, 2 * π / 3 < τ ∧ kinkU τ = v ∧ kinkW τ = -v := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have e0 : kinkU 0 = -12 := by
    rw [kinkU, kinkP_of_cos_nonneg (by simp) (by norm_num), stop_of_le (by norm_num)]; norm_num
  obtain ⟨τ, hτ, hv⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 4 by norm_num)
    contDiff_kinkU.continuous.continuousOn
    (show v ∈ Icc (kinkU 0) (kinkU 4) by
      rw [e0, kinkU_of_le_sq (show (15 : ℝ) ≤ 4 ^ 2 by norm_num)]; constructor <;> linarith)
  obtain ⟨ht, hw⟩ := kink_near hτ.1 (hv ▸ h)
  exact ⟨τ, ht, hv, hv ▸ hw⟩

lemma smoothedW_near {τ : ℝ} (hτ : 0 ≤ τ) (h : |kinkU τ| < 2) :
    smoothedW τ = √(kinkU τ ^ 2 + 4 * bend (kinkU τ ^ 2)) := by
  obtain ⟨ht, hw⟩ := kink_near hτ h
  have hπ := pi_gt_three
  rw [smoothedW_of_two_le_sq (by nlinarith), hw, signum_of_one_le (by linarith), one_mul, neg_sq]

/-- Off the bend the smoothing has the points of the kink. -/
lemma smoothedW_of_bend {τ : ℝ} (hτ : 0 ≤ τ) (h : bend (kinkU τ ^ 2) = 0) :
    smoothedW τ = |kinkW τ| := by
  rcases le_or_gt τ 1 with h1 | h1
  · have e : smoothedW τ = kinkW τ := by
      simp [smoothedW, branches, smoothTransition.zero_of_nonpos (show τ ^ 2 - 1 ≤ 0 by nlinarith)]
    rcases hτ.eq_or_lt with rfl | h0
    · simp [e, kinkW, tail]
    · rw [e, abs_of_pos (kinkW_pos h0 (by linarith [pi_gt_three]))]
  · have hY : smoothTransition (τ ^ 2 - 1) = 1 ∨ τ < π := by
      rcases lt_or_ge τ π with h | h
      · exact .inr h
      · exact .inl (smoothTransition.one_of_one_le (by nlinarith [pi_gt_three]))
    simp only [smoothedW, branches, h, origin_eq_zero (show 1 / 2 ≤ τ ^ 2 by nlinarith),
      signum_of_one_le h1.le, mul_zero, add_zero, one_mul, Real.sqrt_sq_eq_abs]
    rcases hY with h | h
    · rw [h]; ring
    · rw [abs_of_pos (kinkW_pos (by linarith) h)]; ring

lemma kinkZ_of_nonneg {τ : ℝ} (h : 0 ≤ τ) : kinkZ τ = 0 := by
  simp [kinkZ, smoothTransition.zero_of_nonpos (show -τ ≤ 0 by linarith)]

lemma kinkZ_of_bend {τ : ℝ} (h : bend (kinkU τ ^ 2) = 0) : kinkZ τ = 0 := by simp [kinkZ, h]

theorem range_kinkPt_inter : range kinkPt ∩ modelBox = crossingModel ∩ modelBox := by
  ext p
  rw [exists_pt p]
  generalize p 0 - p 1 = u, p 0 + p 1 = w, p 2 = z
  simp only [mem_inter_iff, mem_range, kinkPt, pt_eq_iff, crossingModel, mem_union, mem_ofPred_eq,
    Closure.pt_zero, Closure.pt_one, Closure.pt_two]
  refine and_congr_left fun hbox => ⟨?_, ?_⟩
  · rintro ⟨τ, rfl, rfl, rfl⟩
    have hu := (abs_lt_two_of_mem_modelBox hbox).1
    rcases le_or_gt 0 τ with hτ | hτ
    · exact .inr ⟨by linarith [(kink_near hτ hu).2], kinkZ_of_nonneg hτ⟩
    · obtain ⟨ht, hw⟩ := kink_near (τ := -τ) (by linarith) (by rwa [kinkU_neg])
      rw [kinkW_neg, kinkU_neg, neg_inj] at hw
      refine .inl ⟨by rw [hw]; ring, ?_⟩
      rw [kinkZ, smoothTransition.one_of_one_le (by linarith [pi_gt_three]), mul_one, hw]
      ring_nf
  · have hu := (abs_lt_two_of_mem_modelBox hbox).1
    obtain ⟨τ, ht, hU, hW⟩ := exists_kink_near hu
    rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · obtain rfl : w = u := by linarith
      refine ⟨-τ, by rw [kinkU_neg, hU], by rw [kinkW_neg, hW, neg_neg], ?_⟩
      rw [kinkZ, neg_neg, kinkU_neg, hU,
        smoothTransition.one_of_one_le (by linarith [pi_gt_three]), mul_one]
      ring_nf
    · obtain rfl : w = -u := by linarith
      exact ⟨τ, hU, hW, kinkZ_of_nonneg (by linarith [pi_pos])⟩

theorem range_smoothPt_inter : range smoothPt ∩ modelBox = smoothingModelB ∩ modelBox := by
  ext p
  rw [exists_pt p]
  generalize p 0 - p 1 = u, p 0 + p 1 = w, p 2 = z
  simp only [mem_inter_iff, mem_range, smoothPt, pt_eq_iff, smoothingModelB, mem_ofPred_eq,
    Closure.pt_zero, Closure.pt_one, Closure.pt_two,
    show (u + w) / 2 - (w - u) / 2 = u by ring,
    show (u + w) / 2 * ((w - u) / 2) = (w ^ 2 - u ^ 2) / 4 by ring]
  refine and_congr_left fun hbox => ⟨?_, ?_⟩
  · rintro ⟨τ, rfl, rfl, rfl⟩
    have hu := (abs_lt_two_of_mem_modelBox hbox).1
    refine ⟨?_, rfl⟩
    have key : smoothedW τ ^ 2 = kinkU τ ^ 2 + 4 * bend (kinkU τ ^ 2) := by
      rcases le_or_gt 0 τ with hτ | hτ
      · rw [smoothedW_near hτ hu, Real.sq_sqrt]
        nlinarith [bend_nonneg (kinkU τ ^ 2)]
      · have := smoothedW_near (τ := -τ) (by linarith) (by rwa [kinkU_neg])
        rw [smoothedW_neg, kinkU_neg] at this
        rw [← neg_sq, this, Real.sq_sqrt]
        nlinarith [bend_nonneg (kinkU τ ^ 2)]
    rw [key]; ring
  · rintro ⟨h, rfl⟩
    have hu := (abs_lt_two_of_mem_modelBox hbox).1
    obtain ⟨τ, ht, hU, -⟩ := exists_kink_near hu
    have hs := smoothedW_near (τ := τ) (by linarith [pi_pos]) (by rwa [hU])
    rw [hU, show u ^ 2 + 4 * bend (u ^ 2) = w ^ 2 by linarith, Real.sqrt_sq_eq_abs] at hs
    rcases le_or_gt 0 w with hw | hw
    · exact ⟨τ, hU, by rw [hs, abs_of_nonneg hw], rfl⟩
    · exact ⟨-τ, by rw [kinkU_neg, hU], by rw [smoothedW_neg, hs, abs_of_neg hw, neg_neg], rfl⟩

lemma bend_eq_zero_of_kinkPt {τ : ℝ} (h : kinkPt τ ∉ modelBox) : bend (kinkU τ ^ 2) = 0 := by
  by_contra hb
  have hu := abs_lt_half_of_bend hb
  refine h (pt_mem_modelBox_of_abs ?_ (abs_kinkZ_lt τ))
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [(kink_near hτ (by linarith)).2, abs_neg]; linarith
  · have hw := (kink_near (τ := -τ) (by linarith) (by rw [kinkU_neg]; linarith)).2
    rw [kinkW_neg, kinkU_neg, neg_inj] at hw
    rw [hw]; linarith

lemma bend_eq_zero_of_smoothPt {τ : ℝ} (h : smoothPt τ ∉ modelBox) : bend (kinkU τ ^ 2) = 0 := by
  by_contra hb
  have hu := abs_lt_half_of_bend hb
  refine h (pt_mem_modelBox_of_abs ?_ (by norm_num))
  have hw : |smoothedW τ| = √(kinkU τ ^ 2 + 4 * bend (kinkU τ ^ 2)) := by
    rcases le_or_gt 0 τ with hτ | hτ
    · rw [smoothedW_near hτ (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)]
    · have := smoothedW_near (τ := -τ) (by linarith) (by rw [kinkU_neg]; linarith)
      rw [smoothedW_neg, kinkU_neg] at this
      rw [← abs_neg, this, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hw]
  linarith [sqrt_smoothing_lt hu]

/-- Off the bend every point of the smoothing is one of the kink, and conversely. -/
lemma kinkPt_eq_smoothPt {τ : ℝ} (h : bend (kinkU τ ^ 2) = 0) :
    (kinkPt τ = smoothPt τ ∧ kinkPt (-τ) = smoothPt (-τ)) ∨
      (kinkPt τ = smoothPt (-τ) ∧ kinkPt (-τ) = smoothPt τ) := by
  have h' : bend (kinkU (-τ) ^ 2) = 0 := by rwa [kinkU_neg]
  have hw : smoothedW τ = kinkW τ ∨ smoothedW τ = -kinkW τ := by
    rcases le_or_gt 0 τ with hτ | hτ
    · rw [smoothedW_of_bend hτ h]; exact abs_choice _
    · have e := smoothedW_of_bend (τ := -τ) (by linarith) h'
      rw [smoothedW_neg, kinkW_neg, abs_neg] at e
      rcases abs_choice (kinkW τ) with c | c <;> rw [c] at e
      exacts [.inr (by linarith), .inl (by linarith)]
  simp only [kinkPt, smoothPt, pt_eq_iff, kinkZ_of_bend h, kinkZ_of_bend h', kinkU_neg,
    kinkW_neg, smoothedW_neg, true_and, and_true]
  rcases hw with e | e
  · exact .inl ⟨e.symm, by rw [e]⟩
  · exact .inr ⟨by rw [e, neg_neg], e.symm⟩

theorem range_smoothPt_diff : range smoothPt \ modelBox = range kinkPt \ modelBox := by
  ext p
  constructor
  · rintro ⟨⟨τ, rfl⟩, h⟩
    refine ⟨?_, h⟩
    rcases kinkPt_eq_smoothPt (bend_eq_zero_of_smoothPt h) with ⟨e, -⟩ | ⟨-, e⟩
    exacts [⟨τ, e⟩, ⟨-τ, e⟩]
  · rintro ⟨⟨τ, rfl⟩, h⟩
    refine ⟨?_, h⟩
    rcases kinkPt_eq_smoothPt (bend_eq_zero_of_kinkPt h) with ⟨e, -⟩ | ⟨e, -⟩
    exacts [⟨τ, e.symm⟩, ⟨-τ, e.symm⟩]

/-- On the loop the kink is given by the cut-off of the oval. -/
lemma kinkU_loop {θ : ℝ} (h : |θ| ≤ π) : kinkU θ =
    (1 - ovalFar θ) * -|4 * sin θ| + ovalFar θ * (-10 - 2 * cos θ) := by
  wlog h0 : 0 ≤ θ
  · have := this (θ := -θ) (by rwa [abs_neg]) (by linarith [not_le.1 h0])
    simpa [kinkU_neg, ovalFar] using this
  rw [abs_of_nonneg h0] at h
  have h12 : θ ^ 2 ≤ 12 := by nlinarith [pi_lt_d2]
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 h
  have hP : kinkP θ = (1 - ovalFar θ) * -|4 * sin θ| + ovalFar θ * (-10 - 2 * cos θ) := by
    rcases le_or_gt 1 θ with h1 | h1
    · simp [kinkP, farHalf, ovalFar, tail_eq_zero h12, signum_of_one_le h1, kinkW_of_sq_le h12,
        abs_of_nonneg hs]
    · have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
      rw [kinkP_of_cos_nonneg hc h12, ovalFar,
        smoothTransition.one_of_one_le (show 1 ≤ 2 * cos θ + 1 by linarith)]
      ring
  rw [kinkU, stop_of_le ?_, hP]
  have := strictMonoOn_kinkP.monotoneOn h0 (mem_Ici.2 pi_pos.le) h
  linarith [kinkP_pi]

lemma ovalU_of_cos_le {θ : ℝ} (h : cos θ ≤ -(1 / 2)) : ovalU θ = -smoothingWidth (4 * sin θ) := by
  simp [ovalU, ovalFar, smoothTransition.zero_of_nonpos (show 2 * cos θ + 1 ≤ 0 by linarith)]

/-- In the cube the oval is the graph of `smoothingWidth`. -/
lemma cos_le_of_ovalPt_mem {θ : ℝ} (h : ovalPt θ ∈ modelBox) : cos θ ≤ -(1 / 2) := by
  by_contra hn
  obtain ⟨hu, hw⟩ := abs_lt_two_of_mem_modelBox h
  rcases le_or_gt 0 (cos θ) with hc | hc
  · have e : ovalU θ = -10 - 2 * cos θ := by
      simp [ovalU, ovalFar, smoothTransition.one_of_one_le (show 1 ≤ 2 * cos θ + 1 by linarith)]
    rw [e] at hu
    linarith [(abs_lt.1 hu).1]
  · have h1 : sin θ ^ 2 < 1 / 4 := by
      have := abs_lt.1 hw
      nlinarith
    nlinarith [sin_sq_add_cos_sq θ, not_le.1 hn]

theorem union_ridgePt_ovalPt_inter :
    (range ridgePt ∪ range ovalPt) ∩ modelBox = smoothingModelA ∩ modelBox := by
  ext p
  rw [exists_pt p]
  generalize p 0 - p 1 = u, p 0 + p 1 = w, p 2 = z
  simp only [mem_inter_iff, mem_union, mem_range, ridgePt, ovalPt, pt_eq_iff, smoothingModelA,
    mem_ofPred_eq, Closure.pt_zero, Closure.pt_one, Closure.pt_two,
    show (u + w) / 2 + (w - u) / 2 = w by ring,
    show (u + w) / 2 * ((w - u) / 2) = (w ^ 2 - u ^ 2) / 4 by ring]
  refine and_congr_left fun hbox => ⟨?_, ?_⟩
  · have key : ∀ {u w : ℝ}, u ^ 2 = smoothingWidth w ^ 2 →
        (w ^ 2 - u ^ 2) / 4 = -bend (w ^ 2) := fun {u w} e => by
      rw [e, smoothingWidth, Real.sq_sqrt (sq_add_bend_pos w).le]; ring
    rintro (⟨w, rfl, rfl, rfl⟩ | ⟨θ, rfl, rfl, rfl⟩)
    · refine ⟨key ?_, rfl⟩
      rw [stop_of_le]
      by_contra h
      have h2 := (abs_lt.1 (abs_lt_two_of_mem_modelBox hbox).1).2
      rcases le_or_gt (smoothingWidth w) 3 with h3 | h3
      · have := strictMonoOn_stop.monotoneOn (mem_Iic.2 (by norm_num : (2 : ℝ) ≤ 3)) h3
          (not_le.1 h).le
        rw [stop_of_le le_rfl] at this
        linarith
      · rw [stop_of_ge h3.le] at h2; linarith
    · refine ⟨key ?_, rfl⟩
      rw [ovalU_of_cos_le (cos_le_of_ovalPt_mem hbox), neg_sq]
  · rintro ⟨h, rfl⟩
    obtain ⟨hu, hw⟩ := abs_lt_two_of_mem_modelBox hbox
    have hr : smoothingWidth w = |u| := by
      rw [smoothingWidth, show w ^ 2 + 4 * bend (w ^ 2) = u ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 u with h0 | h0
    · exact .inl ⟨w, by rw [hr, abs_of_nonneg h0, stop_of_le (by linarith [(abs_lt.1 hu).2])],
        rfl, rfl⟩
    · obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
      refine .inr ⟨π - arcsin (w / 4), ?_, ?_, rfl⟩ <;>
        have hs : sin (arcsin (w / 4)) = w / 4 := sin_arcsin (by linarith) (by linarith)
      · rw [ovalU_of_cos_le, sin_pi_sub, hs, show 4 * (w / 4) = w by ring, hr, abs_of_neg h0,
          neg_neg]
        rw [cos_pi_sub, cos_arcsin, neg_le_neg_iff]
        exact Real.le_sqrt_of_sq_le (by nlinarith)
      · rw [sin_pi_sub, hs]; ring

lemma ovalU_eq_kinkU {θ : ℝ} (h : |θ| ≤ π)
    (hb : ovalPt θ ∉ modelBox ∨ kinkPt θ ∉ modelBox) : ovalU θ = kinkU θ := by
  rw [kinkU_loop h, ovalU]
  by_cases hb' : bend ((4 * sin θ) ^ 2) = 0
  · rw [smoothingWidth_eq_abs hb']
  rcases le_or_gt 0 (cos θ) with hc | hc
  · simp [ovalFar, smoothTransition.one_of_one_le (show 1 ≤ 2 * cos θ + 1 by linarith)]
  exfalso
  have hw := abs_lt_half_of_bend hb'
  have hc' : cos θ ≤ -(1 / 2) := by
    nlinarith [sin_sq_add_cos_sq θ, abs_lt.1 hw]
  have hr : smoothingWidth (4 * sin θ) < 1 := sqrt_smoothing_lt hw
  have h12 : θ ^ 2 ≤ 12 := by nlinarith [pi_lt_d2, sq_abs θ, abs_nonneg θ]
  rcases hb with hb | hb
  · refine hb (pt_mem_modelBox_of_abs ?_ (by norm_num))
    rw [ovalU_of_cos_le hc', abs_neg, abs_of_pos (smoothingWidth_pos _)]
    linarith
  · refine hb (pt_mem_modelBox_of_abs ?_ (abs_kinkZ_lt θ))
    rw [kinkU_loop h, kinkW_of_sq_le h12, ovalFar,
      smoothTransition.zero_of_nonpos (show 2 * cos θ + 1 ≤ 0 by linarith)]
    simp only [sub_zero, one_mul, zero_mul, add_zero, abs_neg, abs_abs]
    linarith

lemma kinkPt_eq_ovalPt {θ : ℝ} (h : |θ| ≤ π)
    (hb : ovalPt θ ∉ modelBox ∨ kinkPt θ ∉ modelBox) : kinkPt θ = ovalPt θ := by
  have h12 : θ ^ 2 ≤ 12 := by nlinarith [pi_lt_d2, sq_abs θ, abs_nonneg θ]
  have hU := ovalU_eq_kinkU h hb
  refine pt_eq_iff.2 ⟨hU.symm, kinkW_of_sq_le h12, ?_⟩
  by_contra hz
  have hb' : bend (kinkU θ ^ 2) ≠ 0 := fun e => hz (kinkZ_of_bend e)
  have hu := abs_lt_half_of_bend hb'
  have hw : |kinkW θ| = |kinkU θ| := by
    rcases le_or_gt 0 θ with h0 | h0
    · rw [(kink_near h0 (by linarith)).2, abs_neg]
    · have := (kink_near (τ := -θ) (by linarith) (by rw [kinkU_neg]; linarith)).2
      rw [kinkW_neg, kinkU_neg, neg_inj] at this
      rw [this]
  rw [kinkW_of_sq_le h12] at hw
  rcases hb with hb | hb
  · exact hb (pt_mem_modelBox_of_abs (by rw [hU, hw]; linarith) (by norm_num))
  · exact hb' (bend_eq_zero_of_kinkPt hb)

/-- Past the crossing the kink is the graph of `smoothingWidth` off the bend. -/
lemma kinkU_tail {τ : ℝ} (h : π ≤ |τ|) : kinkU τ = stop |kinkW τ| := by
  have key : ∀ a, π ≤ a → kinkU a = stop |kinkW a| := fun a ha => by
    have hw : kinkW a ≤ 0 := by
      rcases ha.eq_or_lt with rfl | ha
      · exact kinkW_pi.le
      · exact (kinkW_neg_of_pi_lt ha).le
    rw [abs_of_nonpos hw, kinkU, kinkP_of_two_pi_div_three_le (by linarith [pi_pos])]
  have := key |τ| h
  rcases abs_choice τ with e | e <;> rw [e] at this
  · exact this
  · rwa [kinkU_neg, kinkW_neg, abs_neg] at this

lemma exists_tail (p : ℝ) : ∃ τ, π ≤ |τ| ∧ kinkW τ = p := by
  have key : ∀ p, p ≤ 0 → ∃ τ, π ≤ τ ∧ kinkW τ = p := fun p hp => by
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc' (show π ≤ max 4 (-p) from
      le_max_of_le_left pi_le_four) contDiff_kinkW.continuous.continuousOn
      (show p ∈ Icc (kinkW (max 4 (-p))) (kinkW π) by
        rw [kinkW_pi, kinkW_of_le_sq (by nlinarith [le_max_left 4 (-p)])]
        exact ⟨by linarith [le_max_right 4 (-p)], hp⟩)
    exact ⟨τ, hτ.1, e⟩
  rcases le_or_gt p 0 with hp | hp
  · obtain ⟨τ, h, e⟩ := key p hp
    exact ⟨τ, h.trans (le_abs_self τ), e⟩
  · obtain ⟨τ, h, e⟩ := key (-p) (by linarith)
    exact ⟨-τ, by rw [abs_neg]; exact h.trans (le_abs_self τ), by rw [kinkW_neg, e, neg_neg]⟩

theorem union_ridgePt_ovalPt_diff :
    (range ridgePt ∪ range ovalPt) \ modelBox = range kinkPt \ modelBox := by
  ext p
  constructor
  · rintro ⟨⟨w, rfl⟩ | ⟨θ, rfl⟩, h⟩
    · have hb : bend (w ^ 2) = 0 := by
        by_contra hb
        have hw := abs_lt_half_of_bend hb
        have hr : smoothingWidth w < 1 := sqrt_smoothing_lt hw
        refine h (pt_mem_modelBox_of_abs ?_ (by norm_num))
        rw [stop_of_le (by linarith), abs_of_pos (smoothingWidth_pos w)]
        linarith
      obtain ⟨τ, hτ, e⟩ := exists_tail w
      have hU : kinkU τ = stop (smoothingWidth w) := by
        rw [kinkU_tail hτ, e, smoothingWidth_eq_abs hb]
      refine ⟨⟨τ, pt_eq_iff.2 ⟨hU, e, kinkZ_of_bend ?_⟩⟩, h⟩
      by_contra hz
      have hu := abs_lt_half_of_bend hz
      rw [kinkU_tail hτ, e] at hu
      refine h (pt_mem_modelBox_of_abs ?_ (by norm_num))
      rw [smoothingWidth_eq_abs hb]
      rcases le_or_gt |w| 2 with h2 | h2
      · rw [stop_of_le h2, abs_abs] at hu ⊢; linarith
      · rcases le_or_gt |w| 3 with h3 | h3
        · have := strictMonoOn_stop.monotoneOn (mem_Iic.2 (by norm_num : (2 : ℝ) ≤ 3)) h3 h2.le
          rw [stop_of_le le_rfl] at this
          linarith [(abs_lt.1 hu).2]
        · rw [stop_of_ge h3.le] at hu; norm_num at hu
    · obtain ⟨θ', hθ', e⟩ : ∃ θ', |θ'| ≤ π ∧ ovalPt θ' = ovalPt θ := by
        refine ⟨toIocMod two_pi_pos (-π) θ, ?_, ?_⟩
        · obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc two_pi_pos (-π) θ
          exact abs_le.2 ⟨h1.le, by linarith⟩
        · have hm : toIocMod two_pi_pos (-π) θ = θ - toIocDiv two_pi_pos (-π) θ * (2 * π) := by
            rw [← zsmul_eq_mul]; exact (self_sub_toIocDiv_zsmul two_pi_pos (-π) θ).symm
          rw [ovalPt, ovalPt, ovalU, ovalU, ovalFar, ovalFar, hm, cos_sub_int_mul_two_pi,
            sin_sub_int_mul_two_pi]
      exact ⟨⟨θ', by rw [kinkPt_eq_ovalPt hθ' (.inl (e ▸ h)), e]⟩, h⟩
  · rintro ⟨⟨τ, rfl⟩, h⟩
    refine ⟨?_, h⟩
    rcases le_or_gt |τ| π with hτ | hτ
    · exact .inr ⟨τ, (kinkPt_eq_ovalPt hτ (.inr h)).symm⟩
    · refine .inl ⟨kinkW τ, pt_eq_iff.2 ⟨?_, rfl, (kinkZ_of_bend (bend_eq_zero_of_kinkPt h)).symm⟩⟩
      rw [kinkU_tail hτ.le, smoothingWidth_eq_abs]
      by_contra hb
      have hw := abs_lt_half_of_bend hb
      refine h (pt_mem_modelBox_of_abs ?_ (abs_kinkZ_lt τ))
      rw [kinkU_tail hτ.le, stop_of_le (by linarith), abs_abs]
      linarith

end Canon.Skein.LineKink
