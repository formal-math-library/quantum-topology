import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Components

/-!
# Directions of strands are local

If near a point the points of a diagram lie on a second diagram then its directions there are
directions of the second, so its crossings there are crossings of the second. On an embedded
circle a diagram has no crossing: three rays of a crossing cannot start at one point of a circle.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D D' : CurveDiagram S} {U : Set S.carrier} {x : S.carrier}

/-- Directions at a point depend on the points nearby only. -/
lemma directions_subset_of_inter_subset (hU : IsOpen U) (hx : x ∈ U)
    (h : D.image ∩ U ⊆ D'.image) : D.directions x ⊆ D'.directions x := by
  rintro _ ⟨i, t₀, ht₀, hx₀, r, hr, hend, rfl⟩
  -- a translate of the parameter in the unit interval
  obtain ⟨s, hs, hsx, hsv, hsend⟩ : ∃ s ∈ Icc (0 : ℝ) 1, D.curve i s = x ∧
      curveVelocityWithin S true (D.curve i) s =
        curveVelocityWithin S (D.isArc i) (D.curve i) t₀ ∧ (D.isArc i = true → s = t₀) := by
    cases hi : D.isArc i
    · refine ⟨t₀ - ⌊t₀⌋, ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one t₀]⟩,
        ?_, ?_, fun h => by simp at h⟩
      · rw [← hx₀]
        simpa [sub_eq_add_neg] using (D.isTransverse.periodic hi).int_mul (-⌊t₀⌋) t₀
      · have hI : t₀ - ⌊t₀⌋ ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one t₀]⟩
        rw [D.curveVelocityWithin_true i hI, hi]
        simpa [sub_eq_add_neg] using D.curveVelocityWithin_add_int hi t₀ (-⌊t₀⌋)
    · rw [hi] at ht₀
      exact ⟨t₀, ht₀, hx₀, by rw [D.curveVelocityWithin_true i ht₀, hi], fun _ => rfl⟩
  have := neBot_punctured hs
  have hev : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1 \ {s}] s, D.curve i u ∈ U := by
    have hc : ContinuousWithinAt (D.curve i) (Icc (0 : ℝ) 1) s :=
      ((D.isTransverse.continuousOn i) s (D.Icc_subset_paramDomain i hs)).mono
        (D.Icc_subset_paramDomain i)
    exact ((hc.mono sdiff_subset).tendsto).eventually_mem (hU.mem_nhds (hsx ▸ hx))
  obtain ⟨σ, hσ, hσe⟩ :=
    exists_seq_forall_of_frequently (hev.and eventually_mem_nhdsWithin).frequently
  obtain ⟨j, t, ht, φ, hφ, τ, hτ, hτt, he⟩ := exists_subseq_witness
    (P := fun n j u => D'.curve j u = D.curve i (σ n)) fun n => by
      have hm := h ⟨apply_mem_image i (D.Icc_subset_paramDomain i (hσe n).2.1), (hσe n).1⟩
      rw [← D'.image_toStrands] at hm
      obtain ⟨j, u, hu, e⟩ := mem_iUnion.1 hm
      exact ⟨j, u, hu, e⟩
  obtain ⟨hjx, ρ, hρ, hv, hq, -⟩ := (D.isRegularPath i).exists_smul_velocity (D'.isRegularPath j)
    (fun n => (hσe (φ n)).2.1) hτ (fun n => (hσe (φ n)).2.2)
    ((tendsto_nhdsWithin_iff.1 hσ).1.comp hφ.tendsto_atTop) hτt fun n => (he n).symm
  rw [hsx] at hjx
  rw [← hsv, hv, smul_smul, hjx]
  refine D'.exists_mem_directions j ht (mul_ne_zero hr hρ) fun hj => ?_
  -- at an end the limit of the quotients has the sign of the ends
  have hi : ∀ b, t = endParam b → D.isArc i = true ∧ ∃ a, s = endParam a := fun b hb =>
    (D.isTransverse.mem_marked_iff (D.Icc_subset_paramDomain i hs)).1
      (by rw [hsx, hjx, hb]; exact D'.isTransverse.end_mem_marked hj b)
  have hsgn : ∀ k : ℝ, (∀ n, 0 ≤ k * ((τ n - t) / (σ (φ n) - s))) → 0 ≤ k * ρ := fun k hk =>
    ge_of_tendsto' (hq.const_mul k) hk
  constructor <;> intro htb
  · obtain ⟨hia, a, ha⟩ := hi false htb
    obtain ⟨h0, h1⟩ := hend hia
    rw [← hsend hia] at h0 h1
    cases a
    · have : 0 ≤ 1 * ρ := hsgn 1 fun n => by
        rw [one_mul]
        exact div_nonneg (by linarith [(hτ n).1]) (by
          have := (hσe (φ n)).2.1.1; simp [endParam] at ha; linarith)
      exact mul_pos (h0 ha) (lt_of_le_of_ne (by linarith) hρ.symm)
    · have : 0 ≤ -1 * ρ := hsgn (-1) fun n => by
        rw [neg_one_mul]
        exact neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (by linarith [(hτ n).1]) (by
          have := (hσe (φ n)).2.1.2; simp [endParam] at ha; linarith))
      exact mul_pos_of_neg_of_neg (h1 ha) (lt_of_le_of_ne (by linarith) hρ)
  · obtain ⟨hia, a, ha⟩ := hi true htb
    obtain ⟨h0, h1⟩ := hend hia
    rw [← hsend hia] at h0 h1
    cases a
    · have : 0 ≤ -1 * ρ := hsgn (-1) fun n => by
        rw [neg_one_mul]
        exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [(hτ n).2]) (by
          have := (hσe (φ n)).2.1.1; simp [endParam] at ha; linarith))
      exact mul_neg_of_pos_of_neg (h0 ha) (lt_of_le_of_ne (by linarith) hρ)
    · have : 0 ≤ 1 * ρ := hsgn 1 fun n => by
        rw [one_mul]
        exact div_nonneg_of_nonpos (by linarith [(hτ n).2]) (by
          have := (hσe (φ n)).2.1.2; simp [endParam] at ha; linarith)
      exact mul_neg_of_neg_of_pos (h1 ha) (lt_of_le_of_ne (by linarith) hρ.symm)

/-- A crossing of a diagram near which its points are on a second diagram is a crossing of the
second. -/
lemma mem_crossingPoints_of_inter_subset (hU : IsOpen U) (hx : x ∈ U)
    (h : D.image ∩ U ⊆ D'.image) (hxD : x ∈ D.crossingPoints) : x ∈ D'.crossingPoints := by
  obtain ⟨i, j, s, hs, t, ht, hsx, htx, hne⟩ := hxD
  have hd : ∀ i, ∀ s ∈ innerDomain (D.isArc i), D.curve i s = x →
      ∃ k, ∃ u ∈ innerDomain (D'.isArc k), D'.curve k u = x ∧ ∃ ρ : ℝ,
        curveVelocityWithin S (D.isArc i) (D.curve i) s =
          ρ • curveVelocityWithin S (D'.isArc k) (D'.curve k) u := by
    intro i s hs hsx
    obtain ⟨k, u, hu, hux, ρ, -, -, hv⟩ := directions_subset_of_inter_subset hU hx h
      (show curveVelocityWithin S (D.isArc i) (D.curve i) s ∈ D.directions x from
        ⟨i, s, innerDomain_subset _ hs, hsx, 1, one_ne_zero, fun hi => by
          rw [hi] at hs
          exact ⟨fun _ => one_pos, fun e => absurd e hs.2.ne⟩, (one_smul _ _).symm⟩)
    exact ⟨k, u, (mem_innerDomain_or_eq_endParam hu).resolve_right fun hb =>
      D.isTransverse.notMem_marked hs
        (by rw [hsx, ← hux]; exact (D'.isTransverse.mem_marked_iff hu).2 hb), hux, ρ, hv⟩
  obtain ⟨k, u, hu, hux, hρ⟩ := hd i s hs hsx
  obtain ⟨l, w, hw, hwx, hσ⟩ := hd j t ht htx
  exact ⟨k, l, u, hu, w, hw, hux, hwx, not_samePlace_of_linearIndependent
    (D.isTransverse.2.2.2.2.2.1 i j s hs t ht (hsx.trans htx.symm) hne) hu hw hρ hσ⟩

/-- Diagrams with the same points off a closed set have the same crossings off it. -/
lemma crossingPoints_sdiff_eq {W : Set S.carrier} (hW : IsClosed W)
    (h : D.image \ W = D'.image \ W) : D.crossingPoints \ W = D'.crossingPoints \ W :=
  Set.ext fun _ =>
    ⟨fun hx => ⟨mem_crossingPoints_of_inter_subset hW.isOpen_compl hx.2
      (fun _ hy => (h.le hy).1) hx.1, hx.2⟩,
     fun hx => ⟨mem_crossingPoints_of_inter_subset hW.isOpen_compl hx.2
      (fun _ hy => (h.ge hy).1) hx.1, hx.2⟩⟩

/-- A crossing has no neighbourhood in which the diagram lies on an embedded circle. -/
lemma not_exists_circle_of_isCrossingWindow {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : D.IsCrossingWindow φ) {f : closedBall (0 : ℂ) 1 → S.carrier}
    (hf : Topology.IsEmbedding f) (hU : IsOpen U) (hx : φ 0 ∈ U)
    (h : D.image ∩ U ⊆ f '' {z | ‖(z : ℂ)‖ = 1}) : False := by
  obtain ⟨⟨hsm, hinj, -⟩, hcross⟩ := hφ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hsm.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hx))
  -- three of the four rays
  let e : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  have hen : ∀ k, ‖e k‖ = 1 := fun k => by fin_cases k <;> simp [e]
  have hec : ∀ k (l : ℝ), |l| < 1 → l • e k ∈ crossingShape ∩ modelSquare := fun k l hl => by
    refine ⟨?_, fun m => ?_⟩ <;> fin_cases k <;> simp [e, crossingShape] <;>
      fin_cases m <;> simp [hl]
  set δ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hlt : ∀ l ∈ Icc (0 : ℝ) δ, |l| < 1 ∧ |l| < ε := fun l hl => by
    rw [abs_of_nonneg hl.1]
    exact ⟨by linarith [hl.2, min_le_right (ε / 2) (1 / 2)],
      by linarith [hl.2, min_le_left (ε / 2) (1 / 2)]⟩
  have hmem : ∀ k, ∀ l ∈ Icc (0 : ℝ) δ, φ (l • e k) ∈ f '' {z | ‖(z : ℂ)‖ = 1} := fun k l hl => by
    refine h ⟨(hcross.ge (mem_image_of_mem φ (hec k l (hlt l hl).1))).1, hball ?_⟩
    rw [mem_ball_zero_iff, norm_smul, hen, mul_one]
    exact (hlt l hl).2
  choose w hw hwe using hmem
  let ζ : ℂ := (w 0 0 (left_mem_Icc.2 hδ0.le) : ℂ)
  have hζ : ‖ζ‖ = 1 := hw 0 0 _
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  -- the angle of a point of a ray seen from the centre
  let a : Fin 3 → Icc (0 : ℝ) δ → ℂ := fun k l => (w k l l.2 : ℂ) / ζ
  have hac : ∀ k, Continuous (a k) := fun k =>
    (continuous_subtype_val.comp (hf.continuous_iff.2 ((hsm.continuous.comp (by fun_prop :
      Continuous fun l : Icc (0 : ℝ) δ => (l : ℝ) • e k)).congr
        fun l => (hwe k l l.2).symm))).div_const ζ
  have ha0 : ∀ k, a k ⟨0, left_mem_Icc.2 hδ0.le⟩ = 1 := fun k => by
    have : w k 0 (left_mem_Icc.2 hδ0.le) = w 0 0 (left_mem_Icc.2 hδ0.le) :=
      hf.injective (by rw [hwe, hwe, zero_smul, zero_smul])
    simp [a, this, ζ, div_self hζ0]
  have han : ∀ k l, ‖a k l‖ = 1 := fun k l => by
    simp [a, hζ, show ‖(w k l l.2 : ℂ)‖ = 1 from hw k l l.2]
  -- close to the centre the angle is continuous
  obtain ⟨η, hη, hηslit⟩ : ∃ η ∈ Ioc (0 : ℝ) δ, ∀ k (l : Icc (0 : ℝ) δ), (l : ℝ) ≤ η →
      a k l ∈ Complex.slitPlane := by
    have hev : ∀ k, ∀ᶠ l in 𝓝 (⟨0, left_mem_Icc.2 hδ0.le⟩ : Icc (0 : ℝ) δ),
        a k l ∈ Complex.slitPlane := fun k =>
      ((hac k).tendsto _).eventually_mem (Complex.isOpen_slitPlane.mem_nhds
        (by rw [ha0]; exact Complex.one_mem_slitPlane))
    obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
    refine ⟨min (η / 2) δ, ⟨lt_min (half_pos hη) hδ0, min_le_right _ _⟩, fun k l hl => hb ?_ k⟩
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg l.2.1]
    linarith [min_le_left (η / 2) δ]
  let T := Icc (0 : ℝ) η
  have hT : ∀ l ∈ T, l ∈ Icc (0 : ℝ) δ := fun l hl => ⟨hl.1, hl.2.trans hη.2⟩
  let θ : Fin 3 → T → ℝ := fun k l => Complex.arg (a k ⟨l, hT l l.2⟩)
  have hθc : ∀ k, Continuous (θ k) := fun k => continuous_iff_continuousAt.2 fun l =>
    (Complex.continuousAt_arg (hηslit k ⟨l, hT l l.2⟩ l.2.2)).comp
      (f := fun l : T => a k ⟨l, hT l l.2⟩)
      (((hac k).comp (Continuous.subtype_mk continuous_subtype_val _)).continuousAt)
  have hθinj : ∀ k k' (l l' : T), θ k l = θ k' l' → (l : ℝ) • e k = (l' : ℝ) • e k' :=
    fun k k' l l' he => by
      have hh : a k ⟨l, hT l l.2⟩ = a k' ⟨l', hT l' l'.2⟩ :=
        Complex.ext_norm_arg (by rw [han, han]) he
      have hww : w k l (hT l l.2) = w k' l' (hT l' l'.2) :=
        Subtype.ext ((div_left_inj' hζ0).1 hh)
      exact hinj (by rw [← hwe k l (hT l l.2), hww, hwe])
  let o : T := ⟨0, left_mem_Icc.2 hη.1.le⟩
  let top : T := ⟨η, right_mem_Icc.2 hη.1.le⟩
  have hθ0 : ∀ k, θ k o = 0 := fun k => by
    show Complex.arg (a k ⟨0, _⟩) = 0
    rw [ha0, Complex.arg_one]
  have hne : ∀ k, θ k top ≠ 0 := fun k he => by
    have := congrArg norm (hθinj k k top o (he.trans (hθ0 k).symm))
    simp [top, o, norm_smul, hen, hη.1.ne'] at this
  -- two rays leave to the same side
  obtain ⟨k, k', hkk', hsame⟩ : ∃ k k', k ≠ k' ∧ (0 < θ k top ↔ 0 < θ k' top) := by
    obtain ⟨k, k', hne', he⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k => decide (0 < θ k top)) (by simp)
    exact ⟨k, k', hne', decide_eq_decide.1 he⟩
  have : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨c, hc, hkc, hkc'⟩ : ∃ c, c ≠ 0 ∧ c ∈ range (θ k) ∧ c ∈ range (θ k') := by
    rcases lt_or_gt_of_ne (hne k) with hk | hk
    · have hk' : θ k' top < 0 :=
        (not_lt.1 fun hp => absurd (hsame.2 hp) hk.not_gt).lt_of_ne (hne k')
      refine ⟨max (θ k top) (θ k' top), (max_lt hk hk').ne, ?_, ?_⟩
      · exact intermediate_value_univ top o (hθc k)
          ⟨le_max_left _ _, (max_lt hk hk').le.trans (hθ0 k).ge⟩
      · exact intermediate_value_univ top o (hθc k')
          ⟨le_max_right _ _, (max_lt hk hk').le.trans (hθ0 k').ge⟩
    · have hk' : 0 < θ k' top := hsame.1 hk
      refine ⟨min (θ k top) (θ k' top), (lt_min hk hk').ne', ?_, ?_⟩
      · exact intermediate_value_univ o top (hθc k)
          ⟨(hθ0 k).le.trans (lt_min hk hk').le, min_le_left _ _⟩
      · exact intermediate_value_univ o top (hθc k')
          ⟨(hθ0 k').le.trans (lt_min hk hk').le, min_le_right _ _⟩
  obtain ⟨l, rfl⟩ := hkc
  obtain ⟨l', hl'⟩ := hkc'
  have hll := hθinj k k' l l' hl'.symm
  have hnorm : (l : ℝ) = l' := by
    simpa [norm_smul, hen, abs_of_nonneg l.2.1, abs_of_nonneg l'.2.1] using
      congrArg (fun v => ‖v‖) hll
  have hl0 : (l : ℝ) ≠ 0 := fun e0 => hc (by rw [show l = o from Subtype.ext e0, hθ0])
  rw [← hnorm] at hll
  have hek : e k = e k' := smul_right_injective _ hl0 hll
  fin_cases k <;> fin_cases k' <;> simp [e] at hkk' hek <;>
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hek
      norm_num at this

end Canon.MarkedSurface.CurveDiagram

end
