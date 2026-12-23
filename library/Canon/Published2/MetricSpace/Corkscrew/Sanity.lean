import Canon.Published2.MetricSpace.Corkscrew
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tests for the corkscrew condition

In a normed space the condition at the boundary of an open set is that of Jerison and Kenig, and up
to the constant it is the condition at the points of the set itself.  The half plane satisfies it at
every scale, the strip of width one up to the scale one and not up to the scale two.  A domain with
a cusp does not satisfy it.
-/

namespace Published2.MetricSpace.Sanity

open Metric Set

section General

variable {X : Type*} [MetricSpace X] {Ω S : Set X} {c R : ℝ}

/-- The condition is inherited by smaller constants, smaller scales and fewer points. -/
theorem isCorkscrew_mono {S' : Set X} {c' R' : ℝ} (h : IsCorkscrew Ω S c R) (hS : S' ⊆ S)
    (hc : 0 < c') (hc' : c' ≤ c) (hR : 0 < R') (hR' : R' ≤ R) : IsCorkscrew Ω S' c' R' := by
  refine ⟨hc, hR, fun x hx r h0 hr => ?_⟩
  obtain ⟨y, hy⟩ := h.2.2 x (hS hx) r h0 (hr.trans hR')
  exact ⟨y, (ball_subset_ball (by gcongr)).trans hy⟩

/-- The condition at the points of a set gives, for half the constant, the condition at the points
of its closure. -/
theorem isCorkscrew_closure (h : IsCorkscrew Ω S c R) : IsCorkscrew Ω (closure S) (c / 2) R := by
  refine ⟨half_pos h.1, h.2.1, fun x hx r h0 hr => ?_⟩
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 hx (r / 2) (half_pos h0)
  obtain ⟨y, hy⟩ := h.2.2 z hz (r / 2) (half_pos h0) ((half_le_self h0.le).trans hr)
  refine ⟨y, fun w hw => ?_⟩
  rw [show c / 2 * r = c * (r / 2) by ring] at hw
  have h1 := mem_ball.1 (hy hw).1
  refine ⟨mem_ball.2 ?_, (hy hw).2⟩
  linarith [dist_triangle w z x, dist_comm x z]

end General

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {c R : ℝ}

/-- A ball which meets a set and is not contained in it meets the boundary of the set. -/
theorem exists_mem_ball_frontier {x y : E} {r : ℝ} (hy : y ∈ ball x r) (hyΩ : y ∈ Ω)
    (hb : ¬ ball x r ⊆ Ω) : ∃ q ∈ ball x r, q ∈ frontier Ω := by
  by_contra! h
  obtain ⟨z, hz, hzΩ⟩ := not_subset.1 hb
  have hi : ∀ w ∈ ball x r, w ∈ Ω → w ∈ interior Ω := fun w hw hwΩ =>
    by_contra fun hn => h w hw ⟨subset_closure hwΩ, hn⟩
  have he : ∀ w ∈ ball x r, w ∉ Ω → w ∈ (closure Ω)ᶜ := fun w hw hwΩ hn =>
    h w hw ⟨hn, fun hn' => hwΩ (interior_subset hn')⟩
  obtain ⟨w, -, hw, hw'⟩ := (convex_ball x r).isPreconnected _ _ isOpen_interior
    isClosed_closure.isOpen_compl (fun w hw => (em (w ∈ Ω)).imp (hi w hw) (he w hw))
    ⟨y, hy, hi y hy hyΩ⟩ ⟨z, hz, he z hz hzΩ⟩
  exact hw' (subset_closure (interior_subset hw))

/-- The condition at the boundary gives, for half the constant, the condition at the points of the
set. -/
theorem isCorkscrew_of_frontier (h : IsCorkscrew Ω (frontier Ω) c R) (hc : c ≤ 1) :
    IsCorkscrew Ω Ω (c / 2) R := by
  refine ⟨half_pos h.1, h.2.1, fun x hx r h0 hr => ?_⟩
  by_cases hb : ball x (r / 2) ⊆ Ω
  · have h1 : ball x (c / 2 * r) ⊆ ball x (r / 2) := ball_subset_ball (by nlinarith)
    exact ⟨x, subset_inter (h1.trans (ball_subset_ball (half_le_self h0.le))) (h1.trans hb)⟩
  · obtain ⟨q, hq, hqf⟩ := exists_mem_ball_frontier (mem_ball_self (half_pos h0)) hx hb
    obtain ⟨y, hy⟩ := h.2.2 q hqf (r / 2) (half_pos h0) ((half_le_self h0.le).trans hr)
    refine ⟨y, fun w hw => ?_⟩
    rw [show c / 2 * r = c * (r / 2) by ring] at hw
    have h1 := mem_ball.1 (hy hw).1
    refine ⟨mem_ball.2 ?_, (hy hw).2⟩
    linarith [dist_triangle w q x, mem_ball.1 hq]

/-- For an open set the condition at the boundary is that of Jerison and Kenig: a constant `M` and a
scale `R`, and for each boundary point `q` and `r ≤ R` a point of the set whose distances to `q` and
to the boundary are comparable with `r`. -/
theorem exists_isCorkscrew_frontier_iff (hΩ : IsOpen Ω) :
    (∃ c R, IsCorkscrew Ω (frontier Ω) c R) ↔
      ∃ M > 0, ∃ R > 0, ∀ q ∈ frontier Ω, ∀ r, 0 < r → r ≤ R →
        ∃ a ∈ Ω, r / M < dist a q ∧ dist a q < r ∧ ∀ b ∈ frontier Ω, r / M < dist a b := by
  constructor
  · rintro ⟨c, R, hc, hR, h⟩
    refine ⟨2 / c, by positivity, R, hR, fun q hq r h0 hr => ?_⟩
    obtain ⟨y, hy⟩ := h q hq r h0 hr
    have h1 : 0 < c * r := by positivity
    have h2 : ∀ b ∈ frontier Ω, r / (2 / c) < dist y b := fun b hb => by
      have h3 : b ∉ ball y (c * r) := fun hb' => hΩ.inter_frontier_eq.subset ⟨(hy hb').2, hb⟩
      rw [mem_ball, not_lt, dist_comm] at h3
      refine lt_of_lt_of_le ?_ h3
      rw [div_div_eq_mul_div]
      linarith
    have h3 := hy (mem_ball_self h1)
    exact ⟨y, h3.2, h2 q hq, h3.1, h2⟩
  · rintro ⟨M, hM, R, hR, h⟩
    refine ⟨min (1 / 2) (1 / (2 * M)), R, by positivity, hR, fun q hq r h0 hr => ?_⟩
    obtain ⟨a, ha, -, haq, hab⟩ := h q hq (r / 2) (half_pos h0) ((half_le_self h0.le).trans hr)
    refine ⟨a, subset_inter (fun w hw => ?_) ?_⟩
    · have h1 : min (1 / 2) (1 / (2 * M)) * r ≤ 1 / 2 * r := by gcongr; exact min_le_left _ _
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle w a q]
    · have h1 : min (1 / 2) (1 / (2 * M)) * r ≤ r / 2 / M := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h0.le).trans_eq ?_
        field_simp
      refine (ball_subset_ball h1).trans (by_contra fun hb => ?_)
      obtain ⟨b, hb, hbf⟩ := exists_mem_ball_frontier (mem_ball_self (by positivity)) ha hb
      exact (hab b hbf).not_gt (by rwa [dist_comm])

end Normed

/-- The upper half plane satisfies the condition at every scale, at its points and at those of the
boundary. -/
theorem isCorkscrew_halfPlane {R : ℝ} (hR : 0 < R) :
    IsCorkscrew {z : ℂ | 0 < z.im} {z : ℂ | 0 ≤ z.im} (1 / 2) R := by
  refine ⟨one_half_pos, hR, fun x (hx : 0 ≤ x.im) r h0 _ => ⟨⟨x.re, x.im + r / 2⟩, fun w hw => ?_⟩⟩
  have h1 : dist (⟨x.re, x.im + r / 2⟩ : ℂ) x = r / 2 := by
    rw [Complex.dist_of_re_eq (by rfl), Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos h0)]
  rw [mem_ball] at hw
  refine ⟨mem_ball.2 ?_, ?_⟩
  · linarith [dist_triangle w ⟨x.re, x.im + r / 2⟩ x]
  · have h2 := (Complex.abs_im_le_norm _).trans_lt (dist_eq_norm w _ ▸ hw)
    rw [Complex.sub_im, abs_lt] at h2
    simp only [mem_ofPred_eq]
    linarith [h2.1]

/-- The strip of width one satisfies the condition up to the scale one. -/
theorem isCorkscrew_strip :
    IsCorkscrew {z : ℂ | 0 < z.re ∧ z.re < 1} {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1} (1 / 2) 1 := by
  refine ⟨one_half_pos, one_pos, fun x hx r h0 hr => ?_⟩
  obtain ⟨t, ht, ht', hxt⟩ : ∃ t, r / 2 ≤ t ∧ t ≤ 1 - r / 2 ∧ |t - x.re| ≤ r / 2 := by
    refine ⟨max (r / 2) (min x.re (1 - r / 2)), le_max_left _ _,
      max_le (by linarith) (min_le_right _ _), ?_⟩
    rcases le_total x.re (1 - r / 2) with h | h
    · rw [min_eq_left h]
      rcases le_total (r / 2) x.re with h' | h'
      · simp [max_eq_right h', (half_pos h0).le]
      · rw [max_eq_left h', abs_le]
        constructor <;> linarith [hx.1]
    · rw [min_eq_right h, max_eq_right (by linarith), abs_le]
      constructor <;> linarith [hx.2]
  refine ⟨⟨t, x.im⟩, fun w hw => ?_⟩
  have h1 : dist (⟨t, x.im⟩ : ℂ) x ≤ r / 2 := by
    rwa [Complex.dist_of_im_eq (by rfl), Real.dist_eq]
  rw [mem_ball] at hw
  have h2 := (Complex.abs_re_le_norm _).trans_lt (dist_eq_norm w _ ▸ hw)
  rw [Complex.sub_re, abs_lt] at h2
  refine ⟨mem_ball.2 ?_, ?_, ?_⟩
  · linarith [dist_triangle w ⟨t, x.im⟩ x]
  · linarith [h2.1]
  · linarith [h2.2]

/-- The strip of width one is too narrow for the scale two. -/
theorem not_isCorkscrew_strip :
    ¬ IsCorkscrew {z : ℂ | 0 < z.re ∧ z.re < 1} {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1} (1 / 2) 2 := by
  intro h
  obtain ⟨y, hy⟩ := h.2.2 0 (by simp) 2 two_pos le_rfl
  have h1 : ∀ s : ℝ, |s| < 1 → 0 < y.re + s ∧ y.re + s < 1 := fun s hs =>
    (hy (a := y + s) (by simpa [mem_ball, dist_eq_norm] using hs)).2
  have h2 := (h1 (-3 / 4) (by norm_num [abs_lt])).1
  have h3 := (h1 (3 / 4) (by norm_num [abs_lt])).2
  linarith

/-- A domain with a cusp fails the condition at its boundary. -/
theorem not_isCorkscrew_cusp (c R : ℝ) :
    ¬ IsCorkscrew {z : ℂ | 0 < z.re ∧ |z.im| < z.re ^ 2}
      (frontier {z : ℂ | 0 < z.re ∧ |z.im| < z.re ^ 2}) c R := by
  rintro ⟨hc, hR, h⟩
  have h0 : (0 : ℂ) ∈ frontier {z : ℂ | 0 < z.re ∧ |z.im| < z.re ^ 2} := by
    refine ⟨Metric.mem_closure_iff.2 fun ε hε => ⟨(ε / 2 : ℝ), ?_, ?_⟩, fun h => ?_⟩
    · simp [hε]
    · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    · simpa using (interior_subset h).1
  have hr : 0 < min R (c / 2) := lt_min hR (half_pos hc)
  obtain ⟨y, hy⟩ := h 0 h0 (min R (c / 2)) hr (min_le_left _ _)
  have hcr : 0 < c * min R (c / 2) := mul_pos hc hr
  have h1 : ∀ s : ℝ, |s| < c * min R (c / 2) → |y.im + s| < y.re ^ 2 := fun s hs => by
    have := (hy (a := y + s * Complex.I) (by simpa [mem_ball, dist_eq_norm] using hs)).2.2
    simpa using this
  have h2 := abs_lt.1 (h1 (3 / 4 * (c * min R (c / 2))) (by rw [abs_of_pos] <;> linarith))
  have h3 := abs_lt.1
    (h1 (-(3 / 4 * (c * min R (c / 2)))) (by rw [abs_neg, abs_of_pos] <;> linarith))
  have h4 := (hy (mem_ball_self hcr)).1
  rw [mem_ball_zero_iff] at h4
  have h5 : |y.re| < min R (c / 2) := (Complex.abs_re_le_norm y).trans_lt h4
  have h6 : y.re ^ 2 < min R (c / 2) ^ 2 := sq_lt_sq.2 (by rwa [abs_of_pos hr])
  nlinarith [min_le_right R (c / 2)]

end Published2.MetricSpace.Sanity
