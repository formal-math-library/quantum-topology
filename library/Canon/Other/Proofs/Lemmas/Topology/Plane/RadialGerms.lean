import Canon.Other.Proofs.Lemmas.Topology.Plane.ConvexCrossCuts
import Canon.Other.Proofs.Lemmas.Topology.Plane.RadialHomeomorph

/-!
# Arcs that leave the circle radially

Finitely many disjoint arcs into the open disc from different points of the circle are made radial
near the circle by a homeomorphism of the plane supported in small lenses at those points: the
first piece of an arc in its lens is a cross-cut, and so is a radial segment followed by a straight
one to the same end.

## Main statements

* `Canon.exists_homeomorph_radialGerms`: the homeomorphism.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon

/-- The first time at which an arc from `q` is at distance `ε`. -/
private theorem exists_first_time {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) {ε : ℝ} (hε : 0 < ε)
    (h1 : ε < dist (γ 1) (γ 0)) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, dist (γ τ) (γ 0) = ε ∧ ∀ s ∈ Ico 0 τ, dist (γ s) (γ 0) < ε := by
  set T := Icc (0 : ℝ) 1 ∩ (fun s => dist (γ s) (γ 0)) ⁻¹' {ε}
  have hd : ContinuousOn (fun s => dist (γ s) (γ 0)) (Icc 0 1) :=
    continuous_dist.comp_continuousOn (hc.prodMk continuousOn_const)
  have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hne : T.Nonempty := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc zero_le_one hd ⟨by simpa using hε.le, h1.le⟩
    exact ⟨s, hs, he⟩
  obtain ⟨τ, hτT, hmin⟩ := hT.exists_isMinOn hne continuousOn_id
  have h0 : τ ≠ 0 := fun h => by simpa [h, hε.ne] using hτT.2
  have h1' : τ ≠ 1 := fun h => h1.ne' (by simpa [h] using hτT.2)
  refine ⟨τ, ⟨hτT.1.1.lt_of_ne' h0, hτT.1.2.lt_of_ne h1'⟩, hτT.2, fun s hs => ?_⟩
  by_contra hge
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hs.1
    (hd.mono (Icc_subset_Icc_right (hs.2.le.trans hτT.1.2))) ⟨by simpa using hε.le, not_lt.1 hge⟩
  exact absurd (hmin (a := r) ⟨⟨hr.1, hr.2.trans (hs.2.le.trans hτT.1.2)⟩, he⟩)
    (not_le.2 (hr.2.trans_lt hs.2))

/-- A radial segment followed by a straight one, as an arc. -/
private def bentArc (q m p : ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then segmentArc q m (2 * t) else segmentArc m p (2 * t - 1)

/-- The lens of the disc at a point of the circle. -/
private def lens (q : ℂ) (ε : ℝ) : Set ℂ := closedBall 0 1 ∩ closedBall q ε

/-- The bent arc from a point of the circle is a cross-cut of the lens. -/
private theorem isConvexCrossCut_bentArc {q p : ℂ} {ε : ℝ} (hq : ‖q‖ = 1) (hε : 0 < ε) (hε' : ε < 1)
    (hp : ‖p‖ < 1) (hpq : dist p q = ε) :
    IsConvexCrossCut (lens q ε) (bentArc q ((1 - ε / 2) • q) p) := by
  set m : ℂ := (1 - ε / 2) • q
  have hint : interior (lens q ε) = ball 0 1 ∩ ball q ε := by
    rw [lens, interior_inter, interior_closedBall _ one_ne_zero, interior_closedBall _ hε.ne']
  have hm : ‖m‖ = 1 - ε / 2 := by
    rw [norm_smul, hq, mul_one, Real.norm_of_nonneg (by linarith)]
  have hmq : dist m q = ε / 2 := by
    rw [dist_eq_norm, show m - q = (-(ε / 2)) • q by simp [m, sub_smul], norm_smul, hq, mul_one,
      norm_neg, Real.norm_of_nonneg (by linarith)]
  have hmi : m ∈ interior (lens q ε) := by
    rw [hint, mem_inter_iff, mem_ball_zero_iff, mem_ball, hm, hmq]; constructor <;> linarith
  have hconv : Convex ℝ (lens q ε) := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hqL : q ∈ lens q ε := ⟨by simp [hq], by simpa using hε.le⟩
  have hpL : p ∈ lens q ε := ⟨by simpa using hp.le, by simpa using hpq.le⟩
  have hqf : q ∈ frontier (lens q ε) := ⟨subset_closure hqL, by rw [hint]; simp [hq]⟩
  have hpf : p ∈ frontier (lens q ε) := ⟨subset_closure hpL, by rw [hint]; simp [hpq]⟩
  have hl : ∀ t, t ≤ 1 / 2 → bentArc q m p t = segmentArc q m (2 * t) := fun t ht => if_pos ht
  have hr : ∀ t, 1 / 2 ≤ t → bentArc q m p t = segmentArc m p (2 * t - 1) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hl _ le_rfl]; norm_num [segmentArc]
    · exact if_neg ht.not_ge
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 := fun ht h =>
    ⟨by linarith [ht.1], by linarith⟩
  have hJ : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ t → 2 * t - 1 ∈ Icc (0 : ℝ) 1 := fun ht h =>
    ⟨by linarith, by linarith [ht.2]⟩
  have hmne : m ≠ p := fun h => by rw [h, hpq] at hmq; linarith
  have hqne : q ≠ m := fun h => by rw [← h, dist_self] at hmq; linarith
  have hinjseg : ∀ {a b : ℂ}, a ≠ b → Injective (segmentArc a b) := fun {a b} hab s t h => by
    have e : ∀ u, segmentArc a b u = a + u • (b - a) := fun u => by
      rw [segmentArc, smul_sub, sub_smul, one_smul]; abel
    rw [e, e, add_right_inj] at h
    exact smul_left_injective ℝ (sub_ne_zero.2 hab.symm) h
  have cross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      segmentArc q m s = segmentArc m p t → s = 1 ∧ t = 0 := by
    intro s hs t ht h
    have e : t • (p - m) = (1 - s) • (q - m) := by
      simp only [segmentArc, Complex.real_smul] at h ⊢
      push_cast at h ⊢
      linear_combination -h
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [zero_smul, eq_comm, smul_eq_zero] at e
      exact ⟨by linarith [e.resolve_right (sub_ne_zero.2 hqne)], rfl⟩
    exfalso
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ p - m = c • (q - m) := ⟨(1 - s) / t,
      div_nonneg (by linarith [hs.2]) ht.1, by
        rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]⟩
    have hpe : p = (1 - ε / 2 + c * (ε / 2)) • q := by
      rw [← sub_add_cancel p m, hc]; simp only [m, Complex.real_smul]; push_cast; ring
    have hpd : dist p q = |c - 1| * (ε / 2) := by
      rw [hpe, dist_eq_norm, show (1 - ε / 2 + c * (ε / 2)) • q - q = ((c - 1) * (ε / 2)) • q by
        simp only [Complex.real_smul]; push_cast; ring, norm_smul, hq, mul_one, Real.norm_eq_abs,
        abs_mul, abs_of_pos (half_pos hε)]
    have hc3 : c = 3 := by
      rw [hpq] at hpd
      rcases le_total c 1 with h | h
      · rw [abs_of_nonpos (by linarith)] at hpd; nlinarith
      · rw [abs_of_nonneg (by linarith)] at hpd; nlinarith
    rw [hpe, norm_smul, hq, mul_one, Real.norm_eq_abs, hc3, abs_of_nonneg (by linarith)] at hp
    linarith
  refine ⟨?_, fun s hs t ht h => ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (show Continuous fun t => segmentArc q m (2 * t) by
        unfold segmentArc; fun_prop).continuousOn.congr fun t ht => hl t ht.2
    · exact (show Continuous fun t => segmentArc m p (2 * t - 1) by
        unfold segmentArc; fun_prop).continuousOn.congr fun t ht => hr t ht.1
  · rcases le_total s (1 / 2) with hs' | hs' <;> rcases le_total t (1 / 2) with ht' | ht'
    · rw [hl s hs', hl t ht'] at h; linarith [hinjseg hqne h]
    · rw [hl s hs', hr t ht'] at h
      obtain ⟨a, b⟩ := cross _ (hI hs hs') _ (hJ ht ht') h; linarith
    · rw [hr s hs', hl t ht'] at h
      obtain ⟨a, b⟩ := cross _ (hI ht ht') _ (hJ hs hs') h.symm; linarith
    · rw [hr s hs', hr t ht'] at h; linarith [hinjseg hmne h]
  · rw [hl 0 (by norm_num)]; simpa [segmentArc] using hqf
  · rw [hr 1 (by norm_num)]; norm_num [segmentArc]; exact hpf
  · rcases le_total t (1 / 2) with h | h
    · rw [hl t h, segmentArc]
      exact hconv.combo_closure_interior_mem_interior (subset_closure hqL) hmi
        (by linarith) (by linarith [ht.1]) (by ring)
    · rw [hr t h, segmentArc]
      exact hconv.combo_interior_closure_mem_interior hmi (subset_closure hpL)
        (by linarith [ht.2]) (by linarith) (by ring)

/-- Finitely many disjoint arcs that run into the open disc from different points of the circle
are radial near these points after a homeomorphism of the plane that fixes the outside of the disc
and a given closed set that avoids these points. -/
theorem exists_homeomorph_radialGerms {ι : Type*} [Finite ι] {γ : ι → ℝ → ℂ}
    (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (hi : ∀ i, InjOn (γ i) (Icc 0 1))
    (h0 : ∀ i, ‖γ i 0‖ = 1) (hm : ∀ i, MapsTo (γ i) (Ioc 0 1) (ball 0 1))
    (hd : Pairwise fun i j => Disjoint (γ i '' Icc 0 1) (γ j '' Icc 0 1))
    {K : Set ℂ} (hK : IsClosed K) (hqK : ∀ i, γ i 0 ∉ K) :
    ∃ (h : ℂ ≃ₜ ℂ) (δ : ℝ), (∀ z, 1 ≤ ‖z‖ → h z = z) ∧ (∀ z ∈ K, h z = z) ∧ δ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ i, ∀ z, ‖z‖ ≤ 1 → dist z (γ i 0) < δ →
        (z ∈ h '' (⋃ j, γ j '' Icc 0 1) ↔ ∃ r : ℝ, z = r • γ i 0) := by
  classical
  have := Fintype.ofFinite ι
  have hpos : ∀ i, ∃ e > 0, e < 1 ∧ ball (γ i 0) e ⊆ Kᶜ ∧ e < dist (γ i 1) (γ i 0) ∧
      ∀ j ≠ i, Disjoint (ball (γ i 0) e) (γ j '' Icc 0 1) := by
    intro i
    have hcl : IsClosed (K ∪ ⋃ j : {j // j ≠ i}, γ j.1 '' Icc 0 1) := hK.union
      (isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn (hc j.1)).isClosed)
    have hni : γ i 0 ∉ K ∪ ⋃ j : {j // j ≠ i}, γ j.1 '' Icc 0 1 := by
      rintro (h | h)
      · exact hqK i h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hd j.2) hj (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hni
    have h1 : 0 < dist (γ i 1) (γ i 0) := dist_pos.2 fun h => one_ne_zero
      (hi i (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) h)
    refine ⟨min (min e (1 / 2)) (dist (γ i 1) (γ i 0) / 2),
      lt_min (lt_min he (by norm_num)) (half_pos h1),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num),
      fun x hx hxK => hball (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx)
        (.inl hxK),
      (min_le_right _ _).trans_lt (half_lt_self h1), fun j hj => disjoint_left.2 fun x hx hxj =>
        hball (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx)
          (.inr (mem_iUnion.2 ⟨⟨j, hj⟩, hxj⟩))⟩
  choose e he he1 heK hedist hej using hpos
  -- smaller lenses, pairwise disjoint
  have hsep : ∀ i j, i ≠ j → γ i 0 ≠ γ j 0 := fun i j hij h => disjoint_left.1 (hd hij)
    (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
    (h ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  set ε : ι → ℝ := fun i =>
    Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun j =>
      if j = i then e i else min (e i) (dist (γ i 0) (γ j 0) / 2)
  have hεp : ∀ i, 0 < ε i := fun i => (Finset.lt_inf'_iff _).2 fun j _ => by
    split_ifs with h
    exacts [he i, lt_min (he i) (half_pos (dist_pos.2 (hsep i j (Ne.symm h))))]
  have hεe : ∀ i, ε i ≤ e i := fun i =>
    (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq (if_pos rfl)
  have hεd : ∀ i j, i ≠ j → ε i ≤ dist (γ i 0) (γ j 0) / 2 := fun i j hij =>
    (Finset.inf'_le _ (Finset.mem_univ j)).trans ((if_neg hij.symm).trans_le (min_le_right _ _))
  have hU : Pairwise fun i j => Disjoint (ball (γ i 0) (ε i)) (ball (γ j 0) (ε j)) := fun i j hij =>
    ball_disjoint_ball (by
      have := hεd i j hij; have := hεd j i hij.symm; rw [dist_comm (γ j 0)] at this; linarith)
  have key : ∀ i, ∃ (τ : ℝ) (f : ℂ ≃ₜ ℂ), τ ∈ Ioo (0 : ℝ) 1 ∧
      (∀ x, x ∉ ball (γ i 0) (ε i) → f x = x) ∧ (∀ z, 1 ≤ ‖z‖ → f z = z) ∧
      f '' (γ i '' Icc 0 τ) =
        bentArc (γ i 0) ((1 - ε i / 2) • γ i 0) (γ i τ) '' Icc 0 1 := by
    intro i
    obtain ⟨τ, hτ, hτe, hτlt⟩ := exists_first_time (hc i) (hεp i) ((hεe i).trans_lt (hedist i))
    have hε1 : ε i < 1 := (hεe i).trans_lt (he1 i)
    have hint : interior (lens (γ i 0) (ε i)) = ball 0 1 ∩ ball (γ i 0) (ε i) := by
      rw [lens, interior_inter, interior_closedBall _ one_ne_zero,
        interior_closedBall _ (hεp i).ne']
    have hin : ∀ s ∈ Ioc (0 : ℝ) τ, γ i s ∈ ball (0 : ℂ) 1 := fun s hs =>
      hm i ⟨hs.1, hs.2.trans hτ.2.le⟩
    have hm' : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → τ * t ∈ Icc (0 : ℝ) 1 := fun ht =>
      ⟨mul_nonneg hτ.1.le ht.1, (mul_le_of_le_one_right hτ.1.le ht.2).trans hτ.2.le⟩
    have hγcut : IsConvexCrossCut (lens (γ i 0) (ε i)) fun t => γ i (τ * t) := by
      refine ⟨(hc i).comp (by fun_prop) fun t ht => hm' ht,
        fun s hs t ht h => mul_left_cancel₀ hτ.1.ne' (hi i (hm' hs) (hm' ht) h), ?_, ?_,
        fun t ht => ?_⟩
      · rw [mul_zero]
        exact ⟨subset_closure
          ⟨by simp [h0 i], by simpa using (hεp i).le⟩, by rw [hint]; simp [h0 i]⟩
      · rw [mul_one]
        exact ⟨subset_closure ⟨ball_subset_closedBall (hin τ ⟨hτ.1, le_rfl⟩),
          by simpa using hτe.le⟩, by rw [hint]; simp [hτe]⟩
      · rw [hint]
        exact ⟨hin _ ⟨mul_pos hτ.1 ht.1, mul_le_of_le_one_right hτ.1.le ht.2.le⟩,
          hτlt _ ⟨(mul_pos hτ.1 ht.1).le, mul_lt_of_lt_one_right hτ.1 ht.2⟩⟩
    have hcut := isConvexCrossCut_bentArc (h0 i) (hεp i) hε1
      (mem_ball_zero_iff.1 (hin τ ⟨hτ.1, le_rfl⟩)) hτe
    obtain ⟨χ, hχ, hχγ⟩ := exists_homeomorph_crossCut
      ((convex_closedBall _ _).inter (convex_closedBall _ _))
      ((isCompact_closedBall _ _).inter_right isClosed_closedBall)
      ⟨_, hcut.mapsTo (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)⟩ hγcut hcut
      (by simp [bentArc, segmentArc]) (by norm_num [bentArc, segmentArc])
    refine ⟨τ, χ, hτ, fun x hx => hχ x fun h => hx (hint.le h).2,
      fun z hz => hχ z fun h => (mem_ball_zero_iff.1 (hint.le h).1).not_ge hz, ?_⟩
    rw [image_image, show Icc (0 : ℝ) τ = (τ * ·) '' Icc 0 1 by
      rw [image_mul_left_Icc' hτ.1, mul_zero, mul_one], image_image]
    exact image_congr hχγ
  choose τ f hτ hf hfout himg using key
  obtain ⟨H, hH, hHout⟩ := exists_homeomorph_of_disjoint_supports f _ hU hf
  have hHq : ∀ i, H (γ i 0) = γ i 0 := fun i => by
    rw [hH i _ (mem_ball_self (hεp i)), hfout i _ (h0 i).ge]
  -- near each point only the first piece of its arc
  have hnear : ∀ i, ∃ δ > 0, δ ≤ ε i / 2 ∧ ∀ z, dist z (γ i 0) < δ →
      (H.symm z ∈ ball (γ i 0) (ε i) ∧ H.symm z ∉ γ i '' Icc (τ i) 1 ∧
        z ∉ segmentArc ((1 - ε i / 2) • γ i 0) (γ i (τ i)) '' Icc 0 1) := by
    intro i
    have hp : ‖γ i (τ i)‖ < 1 := mem_ball_zero_iff.1 (hm i ⟨(hτ i).1, (hτ i).2.le⟩)
    have hε1 : ε i < 1 := (hεe i).trans_lt (he1 i)
    have hO : IsOpen (H.symm ⁻¹' (ball (γ i 0) (ε i) ∩ (γ i '' Icc (τ i) 1)ᶜ) ∩
        (segmentArc ((1 - ε i / 2) • γ i 0) (γ i (τ i)) '' Icc 0 1)ᶜ) :=
      ((isOpen_ball.inter (isCompact_Icc.image_of_continuousOn ((hc i).mono
        (Icc_subset_Icc_left (hτ i).1.le))).isClosed.isOpen_compl).preimage
          H.symm.continuous).inter
        (isCompact_Icc.image (by unfold segmentArc; fun_prop)).isClosed.isOpen_compl
    have hq : H.symm (γ i 0) = γ i 0 := H.symm_apply_eq.2 (hHq i).symm
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hO (γ i 0) (by
      refine ⟨⟨by rw [hq]; exact mem_ball_self (hεp i), ?_⟩, ?_⟩
      · rintro ⟨s, hs, he⟩
        exact (hτ i).1.not_ge (hi i ⟨(hτ i).1.le.trans hs.1, hs.2⟩ (left_mem_Icc.2 zero_le_one)
          (he.trans hq) ▸ hs.1)
      · rintro ⟨t, ht, he⟩
        have hnorm : ‖segmentArc ((1 - ε i / 2) • γ i 0) (γ i (τ i)) t‖ < 1 :=
          mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1
            (mem_ball_zero_iff.2 (by
              rw [norm_smul, h0 i, mul_one, Real.norm_of_nonneg (by linarith)]
              linarith [hεp i]))
            (mem_ball_zero_iff.2 hp) (sub_nonneg.2 ht.2) ht.1 (by ring))
        rw [he, h0 i] at hnorm
        exact lt_irrefl _ hnorm)
    refine ⟨min δ (ε i / 2), lt_min hδ (half_pos (hεp i)), min_le_right _ _, fun z hz => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hsub (mem_ball.2 (hz.trans_le (min_le_left _ _)))
    exact ⟨h1, h2, h3⟩
  choose δ hδ hδε hnear using hnear
  obtain ⟨δ₀, hδ₀, hδ₀1, hle⟩ : ∃ δ₀ > 0, δ₀ < 1 ∧ ∀ i, δ₀ ≤ δ i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1 / 2, by norm_num, by norm_num, isEmptyElim⟩
    · exact ⟨min (1 / 2) (Finset.univ.inf' Finset.univ_nonempty δ),
        lt_min (by norm_num) ((Finset.lt_inf'_iff _).2 fun i _ => hδ i),
        (min_le_left _ _).trans_lt (by norm_num),
        fun i => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))⟩
  refine ⟨H, δ₀, fun z hz => ?_, fun z hz => hHout z fun i h =>
    heK i (ball_subset_ball (hεe i) h) hz, ⟨hδ₀, hδ₀1⟩, fun i z hz1 hz => ⟨?_, ?_⟩⟩
  · by_cases h : ∃ i, z ∈ ball (γ i 0) (ε i)
    · obtain ⟨i, hi'⟩ := h
      rw [hH i z hi', hfout i z hz]
    · exact hHout z fun i h' => h ⟨i, h'⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hw
    obtain ⟨hwb, hwτ, hseg⟩ := hnear i _ (hz.trans_le (hle i))
    rw [H.symm_apply_apply] at hwb hwτ
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hej i j hne) (ball_subset_ball (hεe i) hwb) hj
    obtain ⟨s, hs, rfl⟩ := hj
    have hsτ : s ≤ τ j := by
      by_contra h
      exact hwτ ⟨s, ⟨(not_le.1 h).le, hs.2⟩, rfl⟩
    have hmem : H (γ j s) ∈ bentArc (γ j 0) ((1 - ε j / 2) • γ j 0) (γ j (τ j)) '' Icc 0 1 := by
      rw [hH j _ hwb, ← himg j]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hs.1, hsτ⟩)
    obtain ⟨t, ht, he⟩ := hmem
    rcases le_or_gt t (1 / 2) with h | h
    · refine ⟨(1 - 2 * t) + 2 * t * (1 - ε j / 2), ?_⟩
      rw [← he, bentArc, if_pos h, segmentArc, smul_smul, ← add_smul]
    · exact absurd ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩,
        by rw [← he, bentArc, if_neg h.not_ge]⟩ hseg
  · rintro ⟨r, rfl⟩
    rw [dist_eq_norm, show r • γ i 0 - γ i 0 = (r - 1) • γ i 0 by rw [sub_smul, one_smul],
      norm_smul, h0 i, mul_one, Real.norm_eq_abs] at hz
    rw [norm_smul, h0 i, mul_one, Real.norm_eq_abs] at hz1
    have hr : r ≤ 1 := (le_abs_self r).trans hz1
    have hr' : 1 - r < ε i / 2 := by
      have := hle i; have := hδε i; have := (abs_lt.1 hz).1; linarith
    have hmem : r • γ i 0 ∈ bentArc (γ i 0) ((1 - ε i / 2) • γ i 0) (γ i (τ i)) '' Icc 0 1 := by
      refine ⟨(1 - r) / ε i, ⟨div_nonneg (by linarith) (hεp i).le,
        (div_le_one (hεp i)).2 (by linarith [hεp i])⟩, ?_⟩
      rw [bentArc, if_pos ((div_le_iff₀ (hεp i)).2 (by linarith)), segmentArc, smul_smul,
        ← add_smul]
      congr 1
      have := (hεp i).ne'
      field_simp
      ring
    rw [← himg i] at hmem
    obtain ⟨w, ⟨s, hs, rfl⟩, he⟩ := hmem
    have hsb : γ i s ∈ ball (γ i 0) (ε i) := by
      by_contra h
      rw [hf i _ h] at he
      rw [he, mem_ball, dist_eq_norm, show r • γ i 0 - γ i 0 = (r - 1) • γ i 0 by
        rw [sub_smul, one_smul], norm_smul, h0 i, mul_one, Real.norm_eq_abs] at h
      have := hle i; have := hδε i; linarith
    exact ⟨γ i s, mem_iUnion.2 ⟨i, s, ⟨hs.1, hs.2.trans (hτ i).2.le⟩, rfl⟩,
      (hH i _ hsb).trans he⟩

end Canon
