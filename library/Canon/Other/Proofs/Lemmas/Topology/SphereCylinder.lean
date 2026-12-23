import Canon.Other.Proofs.Lemmas.Manifold.Circle.Power
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Split
import Canon.Other.Proofs.Lemmas.Topology.Plane.EnclosingCurve
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation

/-!
# The sphere off two points as a cylinder

The sphere without two points is a cylinder with the two points at its ends. A circle in it that
separates the two points is not null-homotopic in the cylinder: in the plane about one of them it
bounds a disc centred there, so its direction has the degree of a small round circle.

## Main results

* `Canon.not_nullhomotopic_circleDir_of_isBounded`
* `Canon.Sphere2.exists_cylinder`
* `Canon.Sphere2.eventually_mem_image_of_end`
-/

noncomputable section

open Set Metric Function Filter Bornology
open scoped Topology unitInterval

namespace Canon

/-- The direction of a Jordan curve that cuts the origin off from infinity is not
null-homotopic. -/
theorem not_nullhomotopic_circleDir_of_isBounded {γ : Circle → ℂ} (hγ : Continuous γ)
    (hγi : Injective γ) (h0 : (0 : ℂ) ∉ range γ)
    (hb : IsBounded (connectedComponentIn (range γ)ᶜ 0)) :
    ¬ (⟨fun u => circleDir (γ u), continuousOn_circleDir.comp_continuous hγ
        fun u e => h0 ⟨u, e⟩⟩ : C(Circle, Circle)).Nullhomotopic := by
  intro hn
  obtain ⟨F, hFc, hFi, hFs, -, hF0⟩ := exists_jordan_disc_centred hγ hγi h0 hb
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → F z ≠ 0 := fun z hz hz0 e =>
    hz0 (hFi hz (mem_closedBall_self zero_le_one) (e.trans hF0.symm))
  -- a small round circle is inside the disc
  obtain ⟨r, hr, hrB⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_image_of_continuousOn_injOn isOpen_ball (hFc.mono ball_subset_closedBall)
      (hFi.mono ball_subset_closedBall)).mem_nhds ⟨0, mem_ball_self one_pos, hF0⟩)
  have hmem : ∀ u : Circle, (r : ℂ) * u ∈ F '' closedBall 0 1 := fun u =>
    image_mono ball_subset_closedBall (hrB (by simp [Circle.norm_coe, abs_of_pos hr]))
  let g : Circle → ℂ := fun u => invFunOn F (closedBall 0 1) ((r : ℂ) * u)
  have hgc : Continuous g :=
    (continuousOn_invFunOn (isCompact_closedBall _ _) hFc hFi).comp_continuous (by fun_prop) hmem
  have hg1 : ∀ u, ‖g u‖ ≤ 1 := fun u => mem_closedBall_zero_iff.1 (invFunOn_mem (hmem u))
  have hFg : ∀ u, F (g u) = (r : ℂ) * u := fun u => invFunOn_eq (hmem u)
  have hg0 : ∀ u, g u ≠ 0 := fun u e => by
    have := hFg u
    rw [e, hF0] at this
    simp [hr.ne'] at this
  -- moved out to the rim, it runs on the curve
  let w : C(Circle, Circle) :=
    ⟨fun u => circleDir (g u), continuousOn_circleDir.comp_continuous hgc hg0⟩
  have hrim : ∀ u, F (w u) ∈ γ '' univ := fun u => image_univ.symm ▸ hFs ▸
    mem_image_of_mem F (mem_sphere_zero_iff_norm.2 (Circle.norm_coe _))
  let q : C(Circle, Circle) := ⟨fun u => invFunOn γ univ (F (w u)),
    (continuousOn_invFunOn isCompact_univ hγ.continuousOn hγi.injOn).comp_continuous
      (hFc.comp_continuous (continuous_subtype_val.comp w.continuous)
        fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe _).le) hrim⟩
  let c : I × Circle → ℂ := fun p =>
    (((1 - (p.1 : ℝ)) * ‖g p.2‖ + p.1 : ℝ) : ℂ) * w p.2
  have hc : ∀ p, c p ∈ closedBall (0 : ℂ) 1 ∧ c p ≠ 0 := fun p => by
    have h₁ := hg1 p.2
    have h₂ := norm_pos_iff.2 (hg0 p.2)
    have hpos : 0 < (1 - (p.1 : ℝ)) * ‖g p.2‖ + p.1 := by
      rcases p.1.2.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [p.1.2.2]
    refine ⟨mem_closedBall_zero_iff.2 ?_,
      mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Circle.coe_ne_zero _)⟩
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    nlinarith [p.1.2.2]
  have hcc : Continuous c := (Complex.continuous_ofReal.comp (by fun_prop)).mul
    (continuous_subtype_val.comp (w.continuous.comp continuous_snd))
  have hid : (ContinuousMap.id Circle).Nullhomotopic := by
    obtain ⟨y, hy⟩ := hn.comp_left q
    refine ⟨y, ContinuousMap.Homotopic.trans ⟨⟨⟨fun p => circleDir (F (c p)),
      continuousOn_circleDir.comp_continuous
        (hFc.comp_continuous hcc fun p => (hc p).1) fun p => hne _ (hc p).1 (hc p).2⟩,
      fun u => ?_, fun u => ?_⟩⟩ hy⟩
    · simp [c, w, norm_mul_circleDir, hFg, circleDir_mul hr]
    · simp [c, q, invFunOn_eq (hrim u)]
  exact one_ne_zero (Circle.eq_zero_of_nullhomotopic_zpow (n := 1) (f := ContinuousMap.id Circle)
    (fun z => (zpow_one z).symm) hid)

namespace Sphere2

/-- If a cylinder in the sphere tends to `b` as it leaves the heights `S` towards infinity, then
near a point off it other than `b` it has only heights in `S`. -/
theorem eventually_mem_image_of_end {H : Circle × ℝ → Sphere2} (hH : Continuous H) {a b : Sphere2}
    (hab : a ≠ b) (ha : a ∉ range H) {S : Set ℝ}
    (hb : ∀ U ∈ 𝓝 b, ∃ K : Set ℝ, IsCompact K ∧ ∀ x : Circle × ℝ, x.2 ∉ S → x.2 ∉ K → H x ∈ U) :
    ∀ᶠ q in 𝓝 a, q ∈ range H → q ∈ H '' (univ ×ˢ S) := by
  obtain ⟨A, B, hA, hB, haA, hbB, hd⟩ := t2_separation hab
  obtain ⟨K, hK, hKB⟩ := hb B (hB.mem_nhds hbB)
  have hc : IsClosed (H '' (univ ×ˢ K)) := ((isCompact_univ.prod hK).image hH).isClosed
  filter_upwards [(hA.sdiff hc).mem_nhds ⟨haA, fun h => ha (image_subset_range _ _ h)⟩] with q hq
  rintro ⟨x, rfl⟩
  by_contra h
  refine disjoint_left.1 hd hq.1 (hKB x (fun hx => h ⟨x, ⟨trivial, hx⟩, rfl⟩) fun hx => ?_)
  exact hq.2 ⟨x, ⟨trivial, hx⟩, rfl⟩

/-- **The sphere off two points**: it is a cylinder with the first point at the bottom end and the
second at the top, in which every circle that separates the two is essential. -/
theorem exists_cylinder {a b : Sphere2} (hab : a ≠ b) :
    ∃ κ : Circle × ℝ → Sphere2, Topology.IsOpenEmbedding κ ∧ range κ = {a, b}ᶜ ∧
      (∀ U ∈ 𝓝 a, ∃ t, ∀ x : Circle × ℝ, x.2 < t → κ x ∈ U) ∧
      (∀ U ∈ 𝓝 b, ∃ t, ∀ x : Circle × ℝ, t < x.2 → κ x ∈ U) ∧
      ∀ J : C(Circle, Circle × ℝ), Injective J →
        a ∉ connectedComponentIn (range (κ ∘ J))ᶜ b → ¬ J.Nullhomotopic := by
  set e := complexChart b
  have ha : a ∈ e.source := by rw [complexChart_source]; exact hab
  have ht : ∀ z, z ∈ e.target := fun z => by rw [complexChart_target]; trivial
  have hsym : Topology.IsOpenEmbedding e.symm :=
    e.symm.isOpenEmbedding (by rw [e.symm_source, complexChart_target])
  let κ : Circle × ℝ → Sphere2 := fun x => e.symm (e a + expPolarPoint x)
  have hκ : Topology.IsOpenEmbedding κ :=
    (hsym.comp (Homeomorph.addLeft (e a)).isOpenEmbedding).comp isOpenEmbedding_expPolarPoint
  -- far out in the plane is near the second point
  have hfar : ∀ U ∈ 𝓝 b, ∃ R, ∀ z, R < ‖z‖ → e.symm z ∈ U := fun U hU => by
    obtain ⟨V, hVU, hV, hbV⟩ := _root_.mem_nhds_iff.1 hU
    have hK : IsCompact (e '' Vᶜ) :=
      hV.isClosed_compl.isCompact.image_of_continuousOn (e.continuousOn.mono fun x hx => by
        rw [complexChart_source]; exact fun h => hx ((mem_singleton_iff.1 h).symm ▸ hbV))
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
    refine ⟨R, fun z hz => hVU (by_contra fun h => ?_)⟩
    exact (hR z ⟨e.symm z, h, e.right_inv (ht z)⟩).not_gt hz
  refine ⟨κ, hκ, ?_, fun U hU => ?_, fun U hU => ?_, fun J hJ hsep hn => ?_⟩
  · ext y
    simp only [mem_range, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg e h
        rw [e.right_inv (ht _), add_eq_left] at this
        exact (Real.exp_pos x.2).ne' (by rw [← norm_expPolarPoint, this, norm_zero])
      · have := e.map_target (ht (e a + expPolarPoint x))
        rw [complexChart_source] at this
        exact this h
    · rintro ⟨hya, hyb⟩
      have hy : y ∈ e.source := by rw [complexChart_source]; exact hyb
      refine ⟨(circleDir (e y - e a), Real.log ‖e y - e a‖), ?_⟩
      show e.symm _ = y
      rw [expPolarPoint_circleDir (sub_ne_zero.2 fun h => hya (e.injOn hy ha h)),
        add_sub_cancel, e.left_inv hy]
  · have hU' : e.symm ⁻¹' U ∈ 𝓝 (e a) :=
      hsym.continuous.continuousAt.preimage_mem_nhds (by rwa [e.left_inv ha])
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU'
    refine ⟨Real.log δ, fun x hx => hδU ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_expPolarPoint]
    exact (Real.exp_lt_exp.2 hx).trans_eq (Real.exp_log hδ)
  · obtain ⟨R, hR⟩ := hfar U hU
    refine ⟨Real.log (max (R + ‖e a‖) 1), fun x hx => hR _ ?_⟩
    have h₁ : max (R + ‖e a‖) 1 < ‖expPolarPoint x‖ := by
      rw [norm_expPolarPoint, ← Real.log_lt_iff_lt_exp (lt_max_of_lt_right one_pos)]
      exact hx
    have h₂ := norm_sub_le (e a + expPolarPoint x) (e a)
    rw [add_sub_cancel_left] at h₂
    linarith [le_max_left (R + ‖e a‖) 1]
  let γ : Circle → ℂ := expPolarPoint ∘ J
  have hγc : Continuous γ := isOpenEmbedding_expPolarPoint.continuous.comp J.continuous
  have h0 : (0 : ℂ) ∉ range γ := fun ⟨u, hu⟩ => (Real.exp_pos (J u).2).ne' (by
    rw [← norm_expPolarPoint, show expPolarPoint (J u) = 0 from hu, norm_zero])
  refine not_nullhomotopic_circleDir_of_isBounded hγc
    (isOpenEmbedding_expPolarPoint.injective.comp hJ) h0 ?_ ?_
  · by_contra hb
    set K := connectedComponentIn (range γ)ᶜ 0
    let T : Set Sphere2 := (fun z => e.symm (e a + z)) '' K
    have haT : a ∈ T := ⟨0, mem_connectedComponentIn h0, by simp [e.left_inv ha]⟩
    have hbT : b ∈ closure T := mem_closure_iff_nhds.2 fun U hU => by
      obtain ⟨R, hR⟩ := hfar U hU
      by_contra! hne
      refine hb (isBounded_iff_forall_norm_le.2 ⟨R + ‖e a‖,
        fun z hz => le_of_not_gt fun h => ?_⟩)
      refine (Set.eq_empty_iff_forall_notMem.1 hne) _ ⟨hR (e a + z) ?_, z, hz, rfl⟩
      have h₂ := norm_sub_le (e a + z) (e a)
      rw [add_sub_cancel_left] at h₂
      linarith
    have hpre : IsPreconnected (insert b T) :=
      (isPreconnected_connectedComponentIn.image _ (hsym.continuous.comp
        (continuous_const_add (e a))).continuousOn).subset_closure (subset_insert _ _)
          (insert_subset hbT subset_closure)
    refine hsep (hpre.subset_connectedComponentIn (mem_insert _ _) ?_ (mem_insert_of_mem _ haT))
    rintro y (rfl | ⟨z, hz, rfl⟩) ⟨u, hu⟩
    · have := e.map_target (ht (e a + expPolarPoint (J u)))
      rw [complexChart_source] at this
      exact this hu
    · exact connectedComponentIn_subset _ _ hz
        ⟨u, add_left_cancel (hsym.injective hu)⟩
  · have := hn.comp_right (⟨Prod.fst, continuous_fst⟩ : C(Circle × ℝ, Circle))
    convert this using 1
    ext u
    exact congrArg Subtype.val (circleDir_expPolarPoint (J u))

end Sphere2

end Canon

end
