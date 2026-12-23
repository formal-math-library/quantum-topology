/-
Sphere components of a doubly compressed surface bound balls on one of its sides.
-/
import Canon.Bridge.Proofs.CassonGordon.Sides
import Canon.Bridge.Proofs.CassonGordon.Spheres
import Canon.Bridge.Proofs.Waldhausen.OpenSides
import Canon.StandardForms.CassonGordon.Proofs.Removed

/-!
# Spheres of the compressed surface on one side

The open sides of a Heegaard splitting have the property that smooth spheres bound balls inside
them.  A sphere of the doubly cut surface that misses the slabs of one system is pushed into an open
side, so it bounds a ball missing the other one; such a ball lies on one side of the cut surface.

## Main results

* `StandardForms.CassonGordon.spheresBoundBalls_sides`
* `StandardForms.CassonGordon.boundsSmoothBallIn_side_or_exists_caps`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- Smooth spheres in the interior of a smooth handlebody bound smooth balls there. -/
theorem spheresBoundBalls_interior [SecondCountableTopology N] (o : Manifold.Orientation (𝓡 3) N)
    {g : ℕ} {H : Set N} (h : Manifold3.IsSmoothHandlebody g H) :
    SpheresBoundBalls (interior H) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_handlebody
  let O : TopologicalSpace.Opens N := ⟨interior H, isOpen_interior⟩
  have hmem : ∀ x : H, (x : N) ∈ interior H ↔
      (e x : ℂ × ℝ) ∈ interior (Manifold3.handlebody g) := fun x => by
    rw [← self_sdiff_frontier, ← self_sdiff_frontier (Manifold3.handlebody g)]
    exact and_congr (iff_of_true x.2 (e x).2) (not_congr (he x))
  let E : interior (Manifold3.handlebody g) ≃ₜ O :=
  { toFun := fun y => ⟨e.symm ⟨y, interior_subset y.2⟩,
      (hmem _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
    invFun := fun x => ⟨e ⟨x, interior_subset x.2⟩, (hmem ⟨x, interior_subset x.2⟩).1 x.2⟩
    left_inv := fun y => Subtype.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact spheresBoundBalls_of_isIrreducible o.toOther O
    ((show Manifold3.IsIrreducible O from Manifold3.forall_bicollar_exists_ball_of_homeomorph E
      (CassonGordon.isIrreducible_interior_handlebody g)).toOther
        (.ofOther (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
          manifoldInterior_eq_univ_of_chartedSpace)))

variable [CompactSpace N] {k : N → ℝ}

/-- The open sides of a splitting function have balls for their smooth spheres inside them. -/
theorem spheresBoundBalls_sides (o : Manifold.Orientation (𝓡 3) N) {g : ℕ}
    (h : Manifold3.IsSmoothHeegaardSplitting g {x | 0 ≤ k x} {x | k x ≤ 0}) :
    SpheresBoundBalls {x | 0 < k x} ∧ SpheresBoundBalls {x | k x < 0} := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hS : {x | k x = 0} = {x | 0 ≤ k x} ∩ {x | k x ≤ 0} :=
    Set.ext fun x => ⟨fun (hx : k x = 0) => ⟨hx.ge, hx.le⟩, fun hx => le_antisymm hx.2 hx.1⟩
  have h1 : {x | 0 < k x} = interior {x | 0 ≤ k x} := by
    rw [← self_sdiff_frontier, ← h.inter_eq_frontier_fst, ← hS]
    exact Set.ext fun x => ⟨fun (hx : 0 < k x) => ⟨hx.le, hx.ne'⟩, fun hx => hx.1.lt_of_ne' hx.2⟩
  have h2 : {x | k x < 0} = interior {x | k x ≤ 0} := by
    rw [← self_sdiff_frontier, ← h.inter_eq_frontier_snd, ← hS]
    exact Set.ext fun x => ⟨fun (hx : k x < 0) => ⟨hx.le, hx.ne⟩, fun hx => hx.1.lt_of_ne hx.2⟩
  exact ⟨h1 ▸ spheresBoundBalls_interior o h.isSmoothHandlebody_fst,
    h2 ▸ spheresBoundBalls_interior o h.isSmoothHandlebody_snd⟩

omit [CompactSpace N] in
/-- A level sphere next to the open side `0 < h` bounds a ball, and the ball misses each open
preconnected set off the side which is not empty and does not meet the sphere. -/
theorem boundsSmoothBallIn_compl_of_push {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) {K : Set N} (hK : IsLevelSphere K)
    (hK0 : K ⊆ {x | f x = 0}) {O C : Set N} (hfO : {x | 0 < f x} ⊆ O)
    (hO : SpheresBoundBalls O) (hC : IsOpen C) (hCp : IsPreconnected C) (hCne : C.Nonempty)
    (hCO : Disjoint C O) (hCK : Disjoint C K) :
    BoundsSmoothBallIn Cᶜ K := by
  obtain ⟨x₁, hx₁⟩ := hCne
  obtain ⟨Φ, X, δ, Ω, hc, hKΩ, -, hδ⟩ := exists_isFlowCollar (E := EuclideanSpace ℝ (Fin 3))
    (W := univ) isOpen_univ hf.contMDiffOn hK.isCompact (subset_univ _)
    (fun x hx => hreg x (hK0 hx)) hK0
  have hline : Continuous fun t : ℝ => Φ t x₁ :=
    hc.continuous_flow.comp (continuous_id.prodMk continuous_const)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), Φ t x₁ ∈ C :=
    hline.continuousAt.eventually_mem (hC.mem_nhds (by simpa [hc.zero] using hx₁))
  obtain ⟨t, ⟨hCt, htδ⟩, ht⟩ :=
    (((hev.and (gt_mem_nhds hδ)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      self_mem_nhdsWithin).exists
  let Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hc.add, neg_add_cancel, hc.zero]
      right_inv := fun x => by rw [← hc.add, add_neg_cancel, hc.zero]
      contMDiff_toFun := hc.contMDiff_time t
      contMDiff_invFun := hc.contMDiff_time (-t) }
  have hsub : Ψ '' K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    refine hfO ?_
    show 0 < f (Φ t x)
    rw [(hc.flow_mem (hKΩ hx) (hK0 hx) (by rwa [abs_of_pos ht])).2.1]
    exact ht
  obtain ⟨hs, U, u, hU, hu, hur, hUK⟩ := hK.image Ψ
  obtain ⟨Φ₀, h1, h2, h3, h4, h5⟩ : BoundsSmoothBallIn O (Ψ '' K) :=
    hUK ▸ hO U u hU hu hur (hUK ▸ hsub) (hUK ▸ hs)
  -- the chart of the pushed ball, pulled back
  obtain ⟨Φ₁, g1, g2, g3, g4, -, g6⟩ : ∃ Φ₁ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ₁ Φ₁.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ₁.symm Φ₁.target ∧
      Φ₁.target = univ ∧ K = Φ₁.symm '' sphere 0 1 ∧ True ∧
      Ψ '' (Φ₁.symm '' closedBall 0 1) ⊆ O := by
    refine ⟨Ψ.toHomeomorph.toOpenPartialHomeomorph.trans Φ₀, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · exact (h1.comp Ψ.contMDiff.contMDiffOn fun x hx => hx.2).congr fun x _ => rfl
    · exact (Ψ.symm.contMDiff.comp_contMDiffOn (h2.mono fun y hy => hy.1)).congr fun x _ => rfl
    · ext x; simp [h3]
    · change K = (Ψ.symm ∘ Φ₀.symm) '' sphere 0 1
      rw [image_comp, ← h4]
      simp [← image_comp]
    · change Ψ '' ((Ψ.symm ∘ Φ₀.symm) '' closedBall 0 1) ⊆ O
      rw [image_comp]
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [Ψ.apply_symm_apply]
      exact h5 hy
  refine ⟨Φ₁, g1, g2, g3, g4, ?_⟩
  set B := Φ₁.symm '' closedBall 0 1
  have hBc : IsClosed B := ((isCompact_closedBall _ _).image_of_continuousOn
    (Φ₁.symm.continuousOn.mono fun y _ => show y ∈ Φ₁.target from g3 ▸ mem_univ y)).isClosed
  have hBo : IsOpen (Φ₁.symm '' ball 0 1) :=
    Φ₁.symm.isOpen_image_of_subset_source isOpen_ball fun y _ => show y ∈ Φ₁.target from
      g3 ▸ mem_univ y
  have hx₁B : x₁ ∉ B := fun h => disjoint_left.1 hCO hCt (g6 (mem_image_of_mem Ψ h))
  refine subset_compl_iff_disjoint_left.2 (disjoint_left.2 fun x hxC hxB => hx₁B ?_)
  -- the inside of the ball is clopen in the preconnected set
  have hsplit : C ⊆ Φ₁.symm '' ball 0 1 ∪ Bᶜ := fun y hy => by
    by_cases hyB : y ∈ B
    · obtain ⟨z, hz, rfl⟩ := hyB
      rcases (mem_closedBall.1 hz).lt_or_eq with hlt | heq
      · exact Or.inl ⟨z, mem_ball.2 hlt, rfl⟩
      · exact absurd (g4.superset ⟨z, mem_sphere.2 heq, rfl⟩) (disjoint_left.1 hCK hy)
    · exact Or.inr hyB
  have hin : C ⊆ Φ₁.symm '' ball 0 1 := hCp.subset_left_of_subset_union hBo hBc.isOpen_compl
    (disjoint_left.2 fun y hy hy' => hy' (image_mono ball_subset_closedBall hy)) hsplit
    ⟨x, hxC, (hsplit hxC).resolve_right fun hx => hx hxB⟩
  exact image_mono ball_subset_closedBall (hin hx₁)

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- A ball that misses the open other side, bounded by zeros of a cut, lies on the cut side. -/
theorem ball_subset_side {h g : N → ℝ} (D : DiscSystem h)
    (hchart : ∀ i, ∀ p ∈ slab (D.height i),
      (0 < g (D.chart i p) ↔ 0 < handleModel (D.height i) p) ∧
        (g (D.chart i p) = 0 ↔ handleModel (D.height i) p = 0))
    (hoff : ∀ x ∉ D.slabs, g x < 0 → h x < 0) {K : Set N} (hK : K ⊆ {x | g x = 0})
    (hball : BoundsSmoothBallIn {x | h x < 0}ᶜ K) : BoundsSmoothBallIn {x | 0 ≤ g x} K := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hball
  refine ⟨Φ, h1, h2, h3, h4, fun x hx => show 0 ≤ g x from not_lt.1 fun hlt => ?_⟩
  rcases D.notMem_slabs_or x with hn | ⟨i, p, hp, rfl⟩
  · exact h5 hx (hoff x hn hlt)
  have hm : handleModel (D.height i) p < 0 := by
    rcases lt_trichotomy (handleModel (D.height i) p) 0 with hm | hm | hm
    · exact hm
    · exact absurd ((hchart i p hp).2.2 hm) hlt.ne
    · exact absurd ((hchart i p hp).1.2 hm) hlt.not_gt
  obtain ⟨J, hJ, hpJ, hJm, y, hy, hy0⟩ := exists_segment_neg D i hp hm
  set B := Φ.symm '' closedBall 0 1
  have hsrc : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), A ⊆ Φ.symm.source := fun A y _ =>
    show y ∈ Φ.target from h3 ▸ mem_univ y
  have hsplit : J ⊆ Φ.symm '' ball 0 1 ∪ Bᶜ := fun y hy => by
    by_cases hyB : y ∈ B
    · obtain ⟨z, hz, rfl⟩ := hyB
      rcases (mem_closedBall.1 hz).lt_or_eq with hlt | heq
      · exact Or.inl ⟨z, mem_ball.2 hlt, rfl⟩
      · obtain ⟨q, hq, hqm, hqy⟩ := hJm _ hy
        have h0 : g (Φ.symm z) = 0 := hK (h4.superset ⟨z, mem_sphere.2 heq, rfl⟩)
        exact absurd ((hchart i q hq).2.1 (hqy ▸ h0)) hqm.ne
    · exact Or.inr hyB
  have hin : J ⊆ Φ.symm '' ball 0 1 := hJ.subset_left_of_subset_union
    (Φ.symm.isOpen_image_of_subset_source isOpen_ball (hsrc _))
    (((isCompact_closedBall _ _).image_of_continuousOn
      (Φ.symm.continuousOn.mono (hsrc _))).isClosed.isOpen_compl)
    (disjoint_left.2 fun y hy hy' => hy' (image_mono ball_subset_closedBall hy)) hsplit
    ⟨_, hpJ, (hsplit hpJ).resolve_right fun hc => hc hx⟩
  exact h5 (image_mono ball_subset_closedBall (hin hy)) hy0

/-- **A sphere of the doubly cut surface** bounds a ball on one of its sides or has caps of both
systems. -/
theorem boundsSmoothBallIn_side_or_exists_caps {h : N → ℝ} {g : ℕ}
    (o : Manifold.Orientation (𝓡 3) N)
    (hsplit : Manifold3.IsSmoothHeegaardSplitting g {x | 0 ≤ h x} {x | h x ≤ 0})
    (hh : IsFreeSplitting h) (hpos : {x | 0 < h x}.Nonempty) (hneg : {x | h x < 0}.Nonempty)
    {P : SystemPair (fun _ => -1) h} (C : PairCut P) {x₀ : N} (hx₀ : C.g x₀ = 0)
    (hsph : Nonempty (connectedComponentIn {x | C.g x = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (BoundsSmoothBallIn {x | 0 ≤ C.g x} (connectedComponentIn {x | C.g x = 0} x₀) ∨
      BoundsSmoothBallIn {x | C.g x ≤ 0} (connectedComponentIn {x | C.g x = 0} x₀)) ∨
      (∃ i b, P.left.cap i b ⊆ connectedComponentIn {x | C.g x = 0} x₀) ∧
      ∃ i b, P.right.cap i b ⊆ connectedComponentIn {x | C.g x = 0} x₀ := by
  set T := {x | C.g x = 0}
  set K := connectedComponentIn T x₀
  have hKT : K ⊆ T := connectedComponentIn_subset T x₀
  obtain ⟨hA, hB⟩ := spheresBoundBalls_sides o hsplit
  obtain ⟨U, hU, hUK⟩ := exists_isOpen_component C.isCut_left'.contMDiff C.isCut_left'.regular hx₀
  have hlevel : IsLevelSphere K :=
    ⟨hsph, U, C.g, hU, C.isCut_left'.contMDiff.contMDiffOn,
      fun x _ hx => C.isCut_left'.regular x hx, hUK.symm⟩
  have hlt : IsOpen {x | h x < 0} := isOpen_lt hh.contMDiff.continuous continuous_const
  have hgt : IsOpen {x | 0 < h x} := isOpen_lt continuous_const hh.contMDiff.continuous
  have hpc : IsPreconnected {x | 0 < h x} :=
    isPreconnected_pos hh.contMDiff hh.regular hh.isPathConnected_nonneg.isConnected.isPreconnected
  have hnc : IsPreconnected {x | h x < 0} := by
    simpa using isPreconnected_pos hh.neg.contMDiff hh.neg.regular
      hh.neg.isPathConnected_nonneg.isConnected.isPreconnected
  by_cases hR : Disjoint K P.right.slabs
  · refine Or.inl (Or.inl (ball_subset_side P.left (pos_iff_chart_left C) ?_ hKT ?_))
    · intro x hx hg
      by_cases hxR : x ∈ P.right.slabs
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hxR
        have hm := (pos_iff_chart_right C i hp).1.1 (neg_pos.2 hg)
        refine neg_pos.1 (((P.right.isMeridianChart i).pos_iff p (P.right.slab_subset i hp)).2 ?_)
        have := hm.trans_le (handleModel_le _ p)
        nlinarith [norm_nonneg p.1]
      · obtain ⟨h1, h2⟩ := pos_iff_off C hx hxR
        rcases lt_trichotomy (h x) 0 with hlt' | heq | hgt'
        exacts [hlt', absurd (h2.2 heq) hg.ne, absurd (h1.2 hgt') hg.not_gt]
    refine boundsSmoothBallIn_compl_of_push (O := {x | 0 < h x}) C.isCut_left.contMDiff
      C.isCut_left.regular hlevel
      (fun x hx => (C.eq_zero_iff x (disjoint_left.1 hR hx)).1 (hKT hx))
      (fun x hx => C.isCut_left.pos_of_pos hx) hA hlt hnc hneg
      (disjoint_left.2 fun x (hx : h x < 0) (hx' : 0 < h x) => hx.not_gt hx')
      (disjoint_left.2 fun x (hx : h x < 0) hxK => ?_)
    -- the side below misses the surface
    have h1 : C.g₁ x = 0 := (C.eq_zero_iff x (disjoint_left.1 hR hxK)).1 (hKT hxK)
    exact absurd (C.isCut_left.nonneg_of_nonneg h1.ge) hx.not_ge
  by_cases hL : Disjoint K P.left.slabs
  · have hK2 : ∀ x ∈ K, C.g₂ x = 0 := fun x hx => neg_eq_zero.1
      ((C.isCut_left'.eq_zero_iff x (C.left'_slabs.symm ▸ disjoint_left.1 hL hx)).1 (hKT hx))
    have hball := ball_subset_side (g := fun x => -C.g x) P.right
      (fun i p hp => pos_iff_chart_right C i hp) (fun x hx hg => neg_lt_zero.2
        (pos_of_pos_off C hx (neg_lt_zero.1 hg))) (fun x hx => neg_eq_zero.2 (hKT hx)) (K := K) ?_
    · exact Or.inl (Or.inr (hball.mono fun x hx => show C.g x ≤ 0 from neg_nonneg.1 hx))
    refine (boundsSmoothBallIn_compl_of_push (O := {x | h x < 0}) C.isCut_right.contMDiff
      C.isCut_right.regular hlevel hK2
      (fun x hx => neg_pos.1 (C.isCut_right.pos_of_pos hx)) hB hgt hpc hpos
      (disjoint_left.2 fun x (hx : 0 < h x) (hx' : h x < 0) => hx.not_gt hx')
      (disjoint_left.2 fun x (hx : 0 < h x) hxK => ?_)).mono (by simp)
    have := C.isCut_right.nonneg_of_nonneg (hK2 x hxK).ge
    linarith
  exact Or.inr ⟨exists_cap_left C hL, exists_cap_right C hR⟩

end StandardForms.CassonGordon
