import Canon.Other.Proofs.Lemmas.Topology.Plane.CollarPush

/-!
# Continuity and smoothness of the push

The push along thin bands is continuous on what is left of the closed domain, ends of the arcs
included, and is smooth with positive Jacobian on what is left of the open domain. Hence what is
left is again a Jordan domain.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology ContDiff

namespace Canon.BoundaryCollar.IsPushWidth

variable {U : Set ℂ} {ι : Type*} [Finite ι] {c : ι → BoundaryCollar U} {l : ι → ℝ → ℝ}
  (h : IsPushWidth c l)

include h

/-- The complement of the bands other than the `i`-th. -/
lemma isOpen_compl_other (i : ι) :
    IsOpen (⋃ (j : ι) (_ : j ≠ i), (c j).band fun s => 3 * l j s)ᶜ :=
  (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
    ((h.thin j).isCompact_band
      (continuous_const.mul (h.contDiff j).continuous)).isClosed).isOpen_compl

omit [Finite ι] in
/-- A point of a band is off all other bands. -/
lemma mem_compl_other {i : ι} {p : ℝ × ℝ} (hp : p ∈ bandDomain fun s => 3 * l i s) :
    c i p ∈ (⋃ (j : ι) (_ : j ≠ i), (c j).band fun s => 3 * l j s)ᶜ := fun h' => by
  obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.1 h'
  exact disjoint_left.1 (h.separated hj.symm) (mem_image_of_mem _ hp) hmem

omit [Finite ι] in
/-- In a collar and off the other bands, the push is given in coordinates. -/
lemma push_eq_of_mem_compl_other {i : ι} {z : ℂ} (hz : z ∈ c i '' halfStrip)
    (ho : z ∈ (⋃ (j : ι) (_ : j ≠ i), (c j).band fun s => 3 * l j s)ᶜ) :
    push c l z = c i (pushStrip (l i) ((c i).inv z)) := by
  conv_lhs => rw [← (c i).apply_inv hz]
  refine h.push_apply_of_forall ((c i).inv_mem hz) fun j hj hmem => ho ?_
  rw [(c i).apply_inv hz] at hmem
  exact mem_iUnion₂.2 ⟨j, hj, .inl hmem⟩

omit [Finite ι] in
/-- The push moves the far points of the bands little. -/
lemma exists_dist_push_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℝ, ∀ i, ∀ z ∈ remainder c l,
    ∀ p ∈ bandDomain (fun s => 3 * l i s), c i p = z → N < |p.1| → dist (push c l z) z < ε := by
  refine ⟨2 / ε, fun i z hz p hp hpz hN => ?_⟩
  subst hpz
  have hq := h.pushStrip_mem (le_of_mem_remainder hz (h.mem_halfStrip hp) rfl) hp.2
  rw [h.push_apply hp]
  have e₁ := (h.thin i p.1).2.2 _ hq
  have e₂ := (h.thin i p.1).2.2 _ hp
  rw [Prod.mk.eta] at e₂
  have e₁' : dist (c i (pushStrip (l i) p)) (c i (p.1, 0)) < 1 / (1 + |p.1|) := e₁
  have : 1 / (1 + |p.1|) < ε / 2 := by
    rw [div_lt_iff₀ hε] at hN
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith [dist_triangle_right (c i (pushStrip (l i) p)) (c i p) (c i (p.1, 0))]

/-- The push is continuous on what is left of the closed domain. -/
theorem continuousOn_push (hU : IsJordanDomain U) : ContinuousOn (push c l) (remainder c l) := by
  intro z hz
  by_cases hex : ∃ i, z ∈ c i '' bandDomain (fun s => 3 * l i s)
  · obtain ⟨i, p, hp, rfl⟩ := hex
    set W := (⋃ (j : ι) (_ : j ≠ i), (c j).band fun s => 3 * l j s)ᶜ
    have hp' := h.mem_halfStrip hp
    have hopen : ∃ O, IsOpen O ∧ O ∩ closure U = c i '' halfStrip := by
      refine ⟨(closure U \ c i '' (halfStrip ∩ univ))ᶜ,
        ((c i).isCompact_closure_diff_image hU isOpen_univ).isClosed.isOpen_compl, ?_⟩
      ext x
      rw [inter_univ]
      exact ⟨fun hx => by_contra fun hn => hx.1 ⟨hx.2, hn⟩,
        fun ⟨q, hq, hqx⟩ => ⟨fun hn => hn.2 ⟨q, hq, hqx⟩, hqx ▸ (c i).mapsTo_closure hq⟩⟩
    obtain ⟨O, hO, hOe⟩ := hopen
    have hnear : remainder c l ∩ (O ∩ W) ∈ 𝓝[remainder c l] (c i p) :=
      inter_mem_nhdsWithin _ ((hO.inter (h.isOpen_compl_other i)).mem_nhds
        ⟨(hOe.symm.subset ⟨p, hp', rfl⟩).1, h.mem_compl_other hp⟩)
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hnear
    have hsub : remainder c l ∩ (O ∩ W) ⊆ c i '' halfStrip := fun x hx =>
      hOe.subset ⟨hx.2.1, hx.1.1⟩
    have hc : ContinuousOn (fun x => c i (pushStrip (l i) ((c i).inv x)))
        (remainder c l ∩ (O ∩ W)) := by
      refine (c i).continuousOn.comp ((contDiff_pushStrip (h.contDiff i) (h.pos i)).continuous
        |>.comp_continuousOn (((c i).continuousOn_inv hU).mono hsub)) fun x hx => ?_
      have hle := le_of_mem_remainder hx.1 ((c i).inv_mem (hsub hx))
        ((c i).apply_inv (hsub hx))
      rcases le_total ((c i).inv x).2 (3 * l i ((c i).inv x).1) with h' | h'
      · exact h.mem_halfStrip (h.pushStrip_mem hle h')
      · rw [pushStrip_of_le (h.pos i) h']
        exact (c i).inv_mem (hsub hx)
    refine (hc _ ?_).congr (fun x hx => h.push_eq_of_mem_compl_other (hsub hx) hx.2.2) ?_
    · exact ⟨hz, ⟨(hOe.symm.subset ⟨p, hp', rfl⟩).1, h.mem_compl_other hp⟩⟩
    · exact h.push_eq_of_mem_compl_other ⟨p, hp', rfl⟩ (h.mem_compl_other hp)
  · have hzfix : push c l z = z := push_of_notMem fun i hi => hex ⟨i, hi⟩
    rw [ContinuousWithinAt, hzfix, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := h.exists_dist_push_lt (half_pos hε)
    have hK : IsCompact (⋃ i, c i '' (bandDomain (fun s => 3 * l i s) ∩ {p | |p.1| ≤ N})) :=
      isCompact_iUnion fun i => ((h.thin i).isCompact_bandDomain_inter
        (continuous_const.mul (h.contDiff i).continuous) N).image_of_continuousOn
        ((c i).continuousOn.mono fun q hq => h.mem_halfStrip hq.1)
    have hzK : z ∉ ⋃ i, c i '' (bandDomain (fun s => 3 * l i s) ∩ {p | |p.1| ≤ N}) := fun h' => by
      obtain ⟨i, q, hq, hqz⟩ := mem_iUnion.1 h'
      exact hex ⟨i, q, hq.1, hqz⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds hzK),
      nhdsWithin_le_nhds (ball_mem_nhds z (half_pos hε))] with x hx hxK hxz
    rw [mem_ball] at hxz
    by_cases hexx : ∃ i, x ∈ c i '' bandDomain (fun s => 3 * l i s)
    · obtain ⟨i, q, hq, hqx⟩ := hexx
      have hfar : N < |q.1| := lt_of_not_ge fun hle =>
        hxK (mem_iUnion.2 ⟨i, q, ⟨hq, hle⟩, hqx⟩)
      linarith [dist_triangle (push c l x) x z, hN i x hx q hq hqx hfar]
    · rw [push_of_notMem fun i hi => hexx ⟨i, hi⟩]
      linarith

/-- On what is left of the open domain the push is smooth with positive Jacobian. -/
theorem contDiffAt_push (hU : IsJordanDomain U) {z : ℂ} (hz : z ∈ openRemainder c l) :
    ContDiffAt ℝ ∞ (push c l) z ∧
      0 < planeWedge (fderiv ℝ (push c l) z 1) (fderiv ℝ (push c l) z I) := by
  by_cases hex : ∃ i, z ∈ c i '' bandDomain (fun s => 3 * l i s)
  · obtain ⟨i, p, hp, rfl⟩ := hex
    have hzr : c i p ∈ remainder c l := (h.openRemainder_eq hU ▸ hz).1
    have hp0 : p ∈ openStrip :=
      ⟨(h.pos i p.1).trans_le (le_of_mem_remainder hzr (h.mem_halfStrip hp) rfl),
        (h.mem_halfStrip hp).2⟩
    have hq0 : pushStrip (l i) p ∈ openStrip := by
      refine ⟨snd_pushStrip_pos (h.pos i) (lt_of_not_ge fun hle => hz.2 ?_),
        (snd_pushStrip_le (h.pos i) hp.2).trans_lt (h.three_mul_lt_one i _)⟩
      exact mem_iUnion.2 ⟨i, .inl ⟨p, ⟨hp.1, hle⟩, rfl⟩⟩
    have heq : push c l =ᶠ[𝓝 (c i p)] fun x => c i (pushStrip (l i) ((c i).inv x)) := by
      filter_upwards [(h.isOpen_compl_other i).mem_nhds (h.mem_compl_other hp),
        ((c i).isOpen_image isOpen_univ).mem_nhds ⟨p, ⟨hp0, mem_univ _⟩, rfl⟩] with x hx hx'
      refine h.push_eq_of_mem_compl_other ?_ hx
      exact image_mono (fun q hq => openStrip_subset_halfStrip hq.1) hx'
    have hP := contDiff_pushStrip (h.contDiff i) (h.pos i)
    have hinv := (c i).contDiffAt_inv hp0
    have hci : ∀ q ∈ openStrip, ContDiffAt ℝ ∞ (c i).toFun q := fun q hq =>
      (c i).contDiffOn.contDiffAt (isOpen_openStrip.mem_nhds hq)
    have hval : (c i).inv (c i p) = p := (c i).inv_apply (openStrip_subset_halfStrip hp0)
    have hcomp : ContDiffAt ℝ ∞ (fun x => c i (pushStrip (l i) ((c i).inv x))) (c i p) :=
      ContDiffAt.comp (c i p) (g := (c i).toFun) (by rw [hval]; exact hci _ hq0)
        (hP.contDiffAt.comp _ hinv)
    refine ⟨hcomp.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.fderiv_eq]
    -- the chain rule
    set A := fderiv ℝ (c i).toFun (pushStrip (l i) p)
    set M := fderiv ℝ (pushStrip (l i)) p
    set B := fderiv ℝ (c i).toFun p
    set C := fderiv ℝ (c i).inv (c i p)
    have hC : HasFDerivAt (c i).inv C (c i p) := (hinv.differentiableAt (by simp)).hasFDerivAt
    have hT : HasFDerivAt (fun x => c i (pushStrip (l i) ((c i).inv x))) (A.comp (M.comp C))
        (c i p) := by
      have h1 : HasFDerivAt (pushStrip (l i)) M ((c i).inv (c i p)) := by
        rw [hval]; exact (hP.differentiable (by simp) p).hasFDerivAt
      have h2 : HasFDerivAt (c i).toFun A (pushStrip (l i) ((c i).inv (c i p))) := by
        rw [hval]; exact ((hci _ hq0).differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp (f := fun x => pushStrip (l i) ((c i).inv x)) (c i p) h2
        (h1.comp (c i p) hC)
    rw [hT.fderiv]
    have hBC : ∀ v, B (C v) = v := by
      have h3 : HasFDerivAt (fun x => c i ((c i).inv x)) (B.comp C) (c i p) := by
        have h2 : HasFDerivAt (c i).toFun B ((c i).inv (c i p)) := by
          rw [hval]; exact ((hci _ hp0).differentiableAt (by simp)).hasFDerivAt
        exact h2.comp _ hC
      have h4 : (fun x => c i ((c i).inv x)) =ᶠ[𝓝 (c i p)] id := by
        filter_upwards [((c i).isOpen_image isOpen_univ).mem_nhds
          ⟨p, ⟨hp0, mem_univ _⟩, rfl⟩] with x hx
        exact (c i).apply_inv (image_mono (fun q hq => openStrip_subset_halfStrip hq.1) hx)
      have h5 := h3.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h4)
      exact fun v => congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h5
    obtain ⟨x, y, hy, hM1, hM2⟩ := fderiv_pushStrip (h.contDiff i) (h.pos i) p
    have hsplit : ∀ w : ℝ × ℝ, w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) :=
      fun w => by simp
    have hMw : ∀ w : ℝ × ℝ,
        M w = w.1 • ((1, 0) : ℝ × ℝ) + (w.1 * x + w.2 * y) • ((0, 1) : ℝ × ℝ) := fun w => by
      conv_lhs => rw [hsplit w]
      rw [map_add, map_smul, map_smul, hM1, hM2]
      simp
    have hdB : planeWedge (B (1, 0)) (B (0, 1)) *
        ((C 1).1 * (C I).2 - (C 1).2 * (C I).1) = 1 := by
      have := planeWedge_map B (1, 0) (0, 1) (C 1).1 (C 1).2 (C I).1 (C I).2
      rw [← hsplit, ← hsplit, hBC, hBC] at this
      rw [mul_comm, ← this]
      simp [planeWedge]
    show 0 < planeWedge (A (M (C 1))) (A (M (C I)))
    rw [hMw, hMw, planeWedge_map]
    refine mul_pos ?_ ((c i).det_pos _ hq0)
    have hdpos := (c i).det_pos _ hp0
    have hdet : 0 < (C 1).1 * (C I).2 - (C 1).2 * (C I).1 :=
      lt_of_not_ge fun hle => by nlinarith [hdB, hdpos]
    nlinarith [mul_pos hy hdet]
  · have hK : IsClosed (⋃ i, (c i).band fun s => 3 * l i s) := isClosed_iUnion_of_finite fun i =>
      ((h.thin i).isCompact_band (continuous_const.mul (h.contDiff i).continuous)).isClosed
    have hz' : z ∉ ⋃ i, (c i).band fun s => 3 * l i s := fun hm => by
      obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hm
      · exact hex ⟨i, hi⟩
      · exact hz.2 (mem_iUnion.2 ⟨i, .inr hi⟩)
    have heq : push c l =ᶠ[𝓝 z] id := by
      filter_upwards [hK.isOpen_compl.mem_nhds hz'] with x hx
      exact push_of_notMem fun i hi => hx (mem_iUnion.2 ⟨i, .inl hi⟩)
    refine ⟨contDiffAt_id.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.fderiv_eq, fderiv_id]
    simp [planeWedge]

/-- What is left of a Jordan domain is a Jordan domain. -/
theorem isJordanDomain_openRemainder (hU : IsJordanDomain U) :
    IsJordanDomain (openRemainder c l) ∧ closure (openRemainder c l) = remainder c l := by
  classical
  set D := remainder c l
  set Q := invFunOn (push c l) D
  have hQ : ∀ y ∈ closure U, Q y ∈ D ∧ push c l (Q y) = y := fun y hy =>
    ⟨invFunOn_mem (h.image_push.ge hy), invFunOn_eq (h.image_push.ge hy)⟩
  have hQinv : ∀ z ∈ D, Q (push c l z) = z := fun z hz => h.injOn_push.leftInvOn_invFunOn hz
  have hD := h.isCompact_remainder hU
  have hcont := h.continuousOn_push hU
  have hQc : ContinuousOn Q (closure U) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨push c l '' (D ∩ C),
      ((hD.inter_right hC).image_of_continuousOn (hcont.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    refine ⟨fun ⟨hy, hyU⟩ => ⟨⟨Q y, ⟨(hQ y hyU).1, hy⟩, (hQ y hyU).2⟩, hyU⟩, ?_⟩
    rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hyU⟩
    refine ⟨?_, hyU⟩
    show Q (push c l z) ∈ C
    rwa [hQinv z hz]
  have hV : openRemainder c l = Q '' U := by
    rw [h.openRemainder_eq hU]
    ext z
    constructor
    · exact fun ⟨hz, hzU⟩ => ⟨_, hzU, hQinv z hz⟩
    · rintro ⟨y, hy, rfl⟩
      have := hQ y (subset_closure hy)
      exact ⟨this.1, by rw [mem_preimage, this.2]; exact hy⟩
  have hcl : closure (openRemainder c l) = D := by
    rw [hV]
    refine subset_antisymm (closure_minimal ?_ hD.isClosed) fun z hz => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (hQ y (subset_closure hy)).1
    · rw [← hQinv z hz]
      exact hQc.image_closure ⟨_, h.mapsTo_push hz, rfl⟩
  refine ⟨⟨h.isOpen_openRemainder hU, ?_, ?_, ?_, ?_⟩, hcl⟩
  · rw [hV]
    exact hU.isConnected.image _ (hQc.mono subset_closure)
  · exact hU.isBounded.subset sdiff_subset
  · intro f hf h0
    obtain ⟨F, hFc, hFi, -, -, hFU, -, -⟩ := hU.exists_conformal_closedBall
    have hball : HasLogOn (fun w => f (Q (F w))) (ball 0 1) := by
      refine hasLogOn_of_convex (convex_ball 0 1) ?_ fun w hw => h0 _ ?_
      · refine hf.continuousOn.comp ((hQc.mono subset_closure).comp
          (hFc.mono ball_subset_closedBall) fun w hw => hFU ▸ mem_image_of_mem F hw) fun w hw => ?_
        exact hV ▸ mem_image_of_mem Q (hFU ▸ mem_image_of_mem F hw)
      · exact hV ▸ mem_image_of_mem Q (hFU ▸ mem_image_of_mem F hw)
    set G := invFunOn F (ball 0 1)
    have hG : ∀ y ∈ U, G y ∈ ball (0 : ℂ) 1 ∧ F (G y) = y := fun y hy =>
      ⟨invFunOn_mem (hFU.ge hy), invFunOn_eq (hFU.ge hy)⟩
    have hGc : ContinuousOn G U := by
      refine continuousOn_iff'.2 fun O hO => ⟨F '' (ball 0 1 ∩ O), ?_, ?_⟩
      · exact isOpen_image_of_continuousOn_injOn (isOpen_ball.inter hO)
          (hFc.mono (inter_subset_left.trans ball_subset_closedBall))
          (hFi.mono (inter_subset_left.trans ball_subset_closedBall))
      · ext y
        refine ⟨fun ⟨hy, hyU⟩ => ⟨⟨G y, ⟨(hG y hyU).1, hy⟩, (hG y hyU).2⟩, hyU⟩, ?_⟩
        rintro ⟨⟨w, ⟨hw, hwO⟩, rfl⟩, hyU⟩
        refine ⟨?_, hyU⟩
        show G (F w) ∈ O
        rwa [hFi (ball_subset_closedBall (hG _ hyU).1) (ball_subset_closedBall hw) (hG _ hyU).2]
    have hVU : MapsTo (push c l) (openRemainder c l) U := fun z hz =>
      (h.openRemainder_eq hU ▸ hz).2
    refine (hball.comp (u := fun z => G (push c l z)) (s := openRemainder c l)
      (hGc.comp (hcont.mono fun z hz => (h.openRemainder_eq hU ▸ hz).1) hVU)
      fun z hz => (hG _ (hVU hz)).1).congr fun z hz => ?_
    show f (Q (F (G (push c l z)))) = f z
    rw [(hG _ (hVU hz)).2, hQinv z (h.openRemainder_eq hU ▸ hz).1]
  · obtain ⟨γ, hγ, hγi, hfr⟩ := hU.exists_curve
    have hmem : ∀ u, γ u ∈ closure U := fun u =>
      frontier_subset_closure (hfr ▸ mem_range_self u)
    refine ⟨fun u => Q (γ u), hQc.comp_continuous hγ hmem, fun u v huv => hγi ?_, ?_⟩
    · rw [← (hQ _ (hmem u)).2, ← (hQ _ (hmem v)).2]
      exact congrArg (push c l) huv
    · rw [(h.isOpen_openRemainder hU).frontier_eq, hcl, h.openRemainder_eq hU]
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        have hnU : push c l z ∉ U := fun hm => hz' ⟨hz, hm⟩
        obtain ⟨u, hu⟩ : push c l z ∈ range γ := by
          rw [← hfr, hU.isOpen.frontier_eq]
          exact ⟨h.mapsTo_push hz, hnU⟩
        exact ⟨u, show Q (γ u) = z by rw [hu, hQinv z hz]⟩
      · rintro ⟨u, rfl⟩
        refine ⟨(hQ _ (hmem u)).1, fun ⟨_, hm⟩ => ?_⟩
        rw [mem_preimage, (hQ _ (hmem u)).2] at hm
        exact (hU.isOpen.frontier_eq ▸ (hfr ▸ mem_range_self u : γ u ∈ frontier U)).2 hm

end Canon.BoundaryCollar.IsPushWidth

end
