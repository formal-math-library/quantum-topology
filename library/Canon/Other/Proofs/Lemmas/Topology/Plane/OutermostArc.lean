import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcCrossing

/-!
# An outermost arc of a pairing of points on the circle

Finitely many points of an arc of the circle are paired by disjoint arcs across the closed disc.
Then one of these arcs has no further point between its ends, and cuts off a disc whose boundary
is this arc and that piece of the circle.

## Main results

* `Canon.exists_outermost_arc`
-/

noncomputable section

open Complex Set Metric
open scoped Real

namespace Canon

/-- Among disjoint arcs across the disc that pair finitely many points of an arc of the circle,
one cuts off a disc which meets the circle in a piece free of the other points. -/
theorem exists_outermost_arc {a b : ℝ} (hba : b ≤ a + 2 * π) {F : Finset ℝ}
    (hFI : ∀ t ∈ F, t ∈ Ioo a b) (hne : F.Nonempty) {σ : ℝ → ℝ} {e : ℝ → ℝ → ℂ}
    (hσ : ∀ t ∈ F, σ t ∈ F ∧ σ t ≠ t) (he : ∀ t ∈ F, IsDiscArc (e t))
    (he₀ : ∀ t ∈ F, e t 0 = Circle.exp t) (he₁ : ∀ t ∈ F, e t 1 = Circle.exp (σ t))
    (hd : ∀ s ∈ F, ∀ t ∈ F, (e s '' Ioo 0 1 ∩ e t '' Ioo 0 1).Nonempty → t = s ∨ t = σ s) :
    ∃ t ∈ F, ∃ (x y : ℝ) (P : ℂ → ℂ),
      ((x = t ∧ y = σ t) ∨ (x = σ t ∧ y = t)) ∧ x < y ∧ (∀ s ∈ F, s ∉ Ioo x y) ∧
      ContinuousOn P (closedBall 0 1) ∧ InjOn P (closedBall 0 1) ∧
      MapsTo P (ball 0 1) (ball 0 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * r)) ∈ e t '' Icc 0 1) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, P (Circle.exp (π * r)) ∈ e t '' Ioo 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * (1 + r))) = Circle.exp (y + r * (x - y)) := by
  classical
  let gap : ℝ → ℕ := fun t => (F.filter fun s => min t (σ t) < s ∧ s < max t (σ t)).card
  obtain ⟨t, ht, hmin⟩ := F.exists_min_image gap hne
  have htt := hσ t ht
  set x := min t (σ t) with hx
  set y := max t (σ t) with hy
  have hxy : x < y := by
    rcases lt_or_gt_of_ne htt.2 with h | h <;> simp [x, y, h.le, h]
  have hxI : x ∈ Ioo a b ∧ y ∈ Ioo a b := by
    rcases lt_or_gt_of_ne htt.2 with h | h <;> simp [x, y, h.le, hFI t ht, hFI _ htt.1]
  have hends : (x = t ∧ y = σ t) ∨ (x = σ t ∧ y = t) := by
    rcases lt_or_gt_of_ne htt.2 with h | h
    · exact .inr ⟨min_eq_right h.le, max_eq_left h.le⟩
    · exact .inl ⟨min_eq_left h.le, max_eq_right h.le⟩
  -- the arc, run from the smaller end
  obtain ⟨u, hu, hu₀, hu₁, huim, huio⟩ : ∃ u, IsDiscArc u ∧ u 0 = Circle.exp x ∧
      u 1 = Circle.exp y ∧ u '' Icc 0 1 ⊆ e t '' Icc 0 1 ∧ u '' Ioo 0 1 ⊆ e t '' Ioo 0 1 := by
    rcases hends with ⟨hxt, hyt⟩ | ⟨hxt, hyt⟩
    · exact ⟨e t, he t ht, hxt ▸ he₀ t ht, hyt ▸ he₁ t ht, Subset.rfl, Subset.rfl⟩
    · have hu := he t ht
      refine ⟨fun s => e t (1 - s), ⟨hu.continuousOn.comp (by fun_prop) fun s hs => ?_,
        fun s hs r hr h => ?_, by simp [hu.norm_one], by simp [hu.norm_zero],
        fun s hs => hu.mapsTo ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩,
        by simp [he₁ t ht, hxt], by simp [he₀ t ht, hyt], ?_, ?_⟩
      · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · have := hu.injOn (x₁ := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
          (x₂ := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ h
        linarith
      all_goals
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
  have hfree : ∀ z ∈ F, z ∉ Ioo x y := by
    intro z hz hzI
    have hw := hσ z hz
    by_cases hwI : σ z ∈ Icc x y
    · refine absurd (hmin z hz) (not_le.2 (Finset.card_lt_card ?_))
      refine (Finset.ssubset_iff_of_subset fun s hs => ?_).2 ⟨z, ?_, ?_⟩
      · simp only [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, (le_min hzI.1.le hwI.1).trans_lt hs.2.1,
          hs.2.2.trans_le (max_le hzI.2.le hwI.2)⟩
      · exact Finset.mem_filter.2 ⟨hz, hzI.1, hzI.2⟩
      · simp only [Finset.mem_filter, not_and, not_lt]
        intro _ h
        rcases lt_or_gt_of_ne hw.2 with h' | h'
        · rw [max_eq_left h'.le]
        · rw [min_eq_left h'.le] at h
          exact absurd h (lt_irrefl _)
    · obtain ⟨δ, hδ, hδe⟩ : ∃ δ ∈ Ioo y (x + 2 * π), Circle.exp δ = Circle.exp (σ z) := by
        rcases not_and_or.1 hwI with h | h
        · refine ⟨σ z + 2 * π, ⟨?_, by linarith [not_le.1 h]⟩, ?_⟩
          · linarith [(hFI _ hw.1).1, hxI.2.2]
          · simp [Circle.exp_add]
        · exact ⟨σ z, ⟨not_le.1 h, by linarith [(hFI _ hw.1).2, hxI.1.1]⟩, rfl⟩
      obtain ⟨s, hs, s', hs', heq⟩ := exists_mem_discArc_of_separated hu hu₀.symm hu₁.symm hzI hδ
        (he z hz).continuousOn
        (fun r hr => by
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr
          · exact mem_closedBall_zero_iff.2 (he z hz).norm_zero.le
          · exact mem_closedBall_zero_iff.2 (he z hz).norm_one.le
          · exact ball_subset_closedBall ((he z hz).mapsTo hr))
        (he₀ z hz) (by rw [hδe]; exact he₁ z hz)
      -- the meeting point is not on the circle
      have hball : ∀ v : ℝ → ℂ, IsDiscArc v → ∀ r ∈ Icc (0 : ℝ) 1, ‖v r‖ < 1 → r ∈ Ioo 0 1 := by
        intro v hv r hr hn
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr
        exacts [absurd hv.norm_zero hn.ne, absurd hv.norm_one hn.ne, hr]
      have hcirc : ∀ v : ℝ → ℂ, IsDiscArc v → ∀ r ∈ Icc (0 : ℝ) 1, ‖v r‖ = 1 → r = 0 ∨ r = 1 := by
        intro v hv r hr hn
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr
        exacts [.inl rfl, .inr rfl, absurd hn (mem_ball_zero_iff.1 (hv.mapsTo hr)).ne]
      have hlt : ‖u s'‖ < 1 := by
        refine lt_of_le_of_ne ?_ fun hn => ?_
        · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs' with rfl | rfl | hr
          · exact hu.norm_zero.le
          · exact hu.norm_one.le
          · exact (mem_ball_zero_iff.1 (hu.mapsTo hr)).le
        -- equal points of the circle have equal angles in `(a, b)`
        have key : ∀ p ∈ Ioo a b, ∀ q ∈ Ioo a b, (Circle.exp p : ℂ) = Circle.exp q → p = q :=
          fun p hp q hq h => eq_of_exp_eq_exp (abs_lt.2
            ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩) (Subtype.ext h)
        rcases hcirc _ (he z hz) _ hs (heq ▸ hn) with rfl | rfl <;>
          rcases hcirc _ hu _ hs' hn with rfl | rfl <;>
          simp only [hu₀, hu₁, he₀ z hz, he₁ z hz] at heq
        · exact hzI.1.ne (key _ hxI.1 _ (hFI _ hz) heq)
        · exact hzI.2.ne' (key _ hxI.2 _ (hFI _ hz) heq)
        · exact hwI (key _ hxI.1 _ (hFI _ hw.1) heq ▸ left_mem_Icc.2 hxy.le)
        · exact hwI (key _ hxI.2 _ (hFI _ hw.1) heq ▸ right_mem_Icc.2 hxy.le)
      rcases hd t ht z hz ⟨u s', huio ⟨s', hball _ hu _ hs' hlt, rfl⟩,
        ⟨s, hball _ (he z hz) _ hs (heq ▸ hlt), heq.symm⟩⟩ with rfl | rfl <;>
        rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith [hzI.1, hzI.2]
  obtain ⟨P, -, ⟨hc, hi, hP⟩, -, -, -, hm, -⟩ := exists_sides hu hxy
    (by linarith [hxI.1.1, hxI.2.2]) hu₀.symm hu₁.symm
  have h₁ : u 1 = circularArc y x 0 := by simp [circularArc, hu₁]
  have h₂ : circularArc y x 1 = u 0 := by simp [circularArc, hu₀]
  have htop : ∀ r ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * r)) = u r := fun r hr => by
    rw [hP, joinCurve_exp h₁ h₂ ⟨hr.1, by linarith [hr.2]⟩]
    simp [joinArcs, hr.2]
  refine ⟨t, ht, x, y, P, hends, hxy, hfree, hc, hi, hm,
    fun r hr => htop r hr ▸ huim ⟨r, hr, rfl⟩,
    fun r hr => htop r (Ioo_subset_Icc_self hr) ▸ huio ⟨r, hr, rfl⟩, fun r hr => ?_⟩
  rw [hP, joinCurve_exp h₁ h₂ ⟨by linarith [hr.1], by linarith [hr.2]⟩, joinArcs_one_add h₁ hr.1]
  rfl

end Canon

end
