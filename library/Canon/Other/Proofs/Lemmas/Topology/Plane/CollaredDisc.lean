import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.Plane.BandStraightening

/-!
# A disc parametrised along a given collar of its rim

An embedded closed disc with an embedded collar of its rim in it has a parametrisation in which the
outer half of the disc runs along the collar: the circle half way along the collar bounds a disc in
the plane, which misses the outer half, and the two fill the disc.

## Main results

* `Canon.IsDiscMap.exists_collared`
-/

noncomputable section

open Set Metric Function Bornology
open scoped Topology

namespace Canon

/-- The closed unit disc has an embedding into itself that is a given embedding of the punctured
disc on its outer half, when that one carries the circle onto itself. -/
theorem exists_discMap_eqOn_outer {q : ℂ → ℂ} (hq : ContinuousOn q (closedBall 0 1 \ {0}))
    (hi : InjOn q (closedBall 0 1 \ {0})) (hm : MapsTo q (closedBall 0 1 \ {0}) (closedBall 0 1))
    (hs : q '' sphere 0 1 = sphere 0 1) :
    ∃ G : ℂ → ℂ, IsDiscMap G ∧ G '' closedBall 0 1 = closedBall 0 1 ∧
      EqOn G q (closedBall 0 1 \ ball 0 (1 / 2)) := by
  classical
  have hout : closedBall (0 : ℂ) 1 \ ball 0 (1 / 2) ⊆ closedBall 0 1 \ {0} := fun z hz =>
    ⟨hz.1, fun h => hz.2 (by rw [mem_singleton_iff.1 h]; simp)⟩
  have hhalf : sphere (0 : ℂ) (1 / 2) ⊆ closedBall 0 1 \ ball 0 (1 / 2) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_closedBall_zero_iff.2 (by rw [hz]; norm_num),
      fun h => (mem_ball_zero_iff.1 h).ne hz⟩
  have hfr : frontier (closedBall (0 : ℂ) (1 / 2)) = sphere 0 (1 / 2) :=
    frontier_closedBall _ (by norm_num)
  obtain ⟨F, hFc, hFi, hFq, hFo, -, hFb, -, hFf⟩ := exists_extension_of_frontier
    (C := closedBall (0 : ℂ) (1 / 2)) (convex_closedBall _ _) (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ (by norm_num)]; exact ⟨0, by simp⟩) (b := q)
    (hq.mono (hfr ▸ hhalf.trans hout)) (hi.mono (hfr ▸ hhalf.trans hout))
  rw [interior_closedBall _ (by norm_num)] at hFo hFb hFf
  rw [hfr] at hFq hFf
  set Ω := F '' ball (0 : ℂ) (1 / 2)
  set A := (fun p : ℝ × Circle => q (p.1 • (p.2 : ℂ))) '' Ioc (1 / 2) 1 ×ˢ univ
  have hAmem : ∀ p ∈ Ioc (1 / 2 : ℝ) 1 ×ˢ (univ : Set Circle),
      p.1 • (p.2 : ℂ) ∈ closedBall (0 : ℂ) 1 \ closedBall 0 (1 / 2) := fun p hp => by
    have : ‖p.1 • (p.2 : ℂ)‖ = p.1 := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos (lt_trans (by norm_num) hp.1.1)]
    exact ⟨mem_closedBall_zero_iff.2 (this.trans_le hp.1.2),
      fun h => (mem_closedBall_zero_iff.1 h).not_gt (this.symm ▸ hp.1.1)⟩
  have hAout : ∀ z ∈ closedBall (0 : ℂ) 1 \ closedBall 0 (1 / 2),
      z ∈ closedBall (0 : ℂ) 1 \ ball 0 (1 / 2) := fun z hz =>
    ⟨hz.1, fun h => hz.2 (ball_subset_closedBall h)⟩
  have hmemA : ∀ z ∈ closedBall (0 : ℂ) 1 \ closedBall 0 (1 / 2), q z ∈ A := fun z hz => by
    have h1 : 1 / 2 < ‖z‖ := not_le.1 fun h => hz.2 (mem_closedBall_zero_iff.2 h)
    have h0 : ‖z‖ ≠ 0 := (lt_trans (by norm_num) h1).ne'
    refine ⟨(‖z‖, ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.1 h0))⟩),
      ⟨⟨h1, mem_closedBall_zero_iff.1 hz.1⟩, mem_univ _⟩, ?_⟩
    show q (‖z‖ • (‖z‖⁻¹ • z)) = q z
    rw [smul_inv_smul₀ h0]
  have hC : ∀ z ∈ closedBall (0 : ℂ) 1 \ closedBall 0 (1 / 2), q z ∉ q '' sphere 0 (1 / 2) := by
    rintro z hz ⟨w, hw, hwz⟩
    exact hz.2 (hi (hout (hhalf hw)) (hout (hAout z hz)) hwz ▸ sphere_subset_closedBall hw)
  -- the outer half avoids the disc inside the middle circle
  have hdisj : ∀ y ∈ A, y ∉ closure Ω := by
    have hA : IsPreconnected A := by
      refine (isPreconnected_Ioc.prod isPreconnected_univ).image _ (hq.comp (by fun_prop) ?_)
      exact fun p hp => hout (hAout _ (hAmem p hp))
    have hnC : ∀ y ∈ A, y ∉ frontier Ω := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hFf]
      exact hC _ (hAmem p hp)
    rcases hA.subset_or_subset hFo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun y hy => or_iff_not_imp_left.2
        fun h hcl => hnC y hy (hFo.frontier_eq ▸ ⟨hcl, h⟩)) with h | h
    · exfalso
      have hsph : sphere (0 : ℂ) 1 ⊆ Ω := by
        rw [← hs]
        rintro _ ⟨z, hz, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hz
        exact h (hmemA z ⟨mem_closedBall_zero_iff.2 hz.le,
          fun h' => absurd (mem_closedBall_zero_iff.1 h') (by rw [hz]; norm_num)⟩)
      -- then the whole outside of the unit disc would be inside
      have hE : IsPreconnected ((fun p : ℝ × Circle => p.1 • (p.2 : ℂ)) '' Ici 1 ×ˢ univ) :=
        (isPreconnected_Ici.prod isPreconnected_univ).image _ (by fun_prop)
      have hEO : (fun p : ℝ × Circle => p.1 • (p.2 : ℂ)) '' Ici 1 ×ˢ univ ⊆ Ω := by
        refine hE.subset_left_of_subset_union hFo isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) ?_
          ⟨1, ⟨(1, 1), ⟨mem_Ici.2 le_rfl, mem_univ _⟩, by simp⟩, hsph (by simp)⟩
        rintro _ ⟨⟨r, u⟩, ⟨hr, -⟩, rfl⟩
        refine or_iff_not_imp_left.2 fun hn hcl => ?_
        have hfrΩ : r • (u : ℂ) ∈ frontier Ω := hFo.frontier_eq.symm ▸ mem_sdiff_of_mem hcl hn
        rw [hFf] at hfrΩ
        obtain ⟨w, hw, hwr⟩ := hfrΩ
        rcases (mem_closedBall_zero_iff.1 (hwr ▸ hm (hout (hhalf hw)))).lt_or_eq with h1 | h1
        · have hr' : ‖r • (u : ℂ)‖ = r := by
            rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
              abs_of_pos (zero_lt_one.trans_le hr)]
          exact h1.not_ge (hr'.symm ▸ hr)
        · exact hn (hsph (mem_sphere_zero_iff_norm.2 h1))
      obtain ⟨M, hM⟩ := hFb.subset_closedBall 0
      have := mem_closedBall_zero_iff.1 (hM (hEO ⟨(|M| + 1, 1),
        ⟨le_add_of_nonneg_left (abs_nonneg M), mem_univ _⟩, rfl⟩))
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity)] at this
      linarith [le_abs_self M]
    · exact fun y hy => h hy
  let G : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 / 2 then F z else q z
  have hGF : EqOn G F (closedBall 0 (1 / 2)) := fun z hz => if_pos (mem_closedBall_zero_iff.1 hz)
  have hGq : EqOn G q (closedBall 0 1 \ ball 0 (1 / 2)) := fun z hz => by
    by_cases h : ‖z‖ ≤ 1 / 2
    · have : ‖z‖ = 1 / 2 :=
        h.antisymm (not_lt.1 fun h' => hz.2 (mem_ball_zero_iff.2 h'))
      exact (if_pos h).trans (hFq (mem_sphere_zero_iff_norm.2 this))
    · exact if_neg h
  have hsplit : closedBall (0 : ℂ) 1 ⊆
      closedBall 0 (1 / 2) ∪ (closedBall 0 1 \ ball 0 (1 / 2)) := fun z hz =>
    (em (z ∈ ball (0 : ℂ) (1 / 2))).imp (fun h => ball_subset_closedBall h) fun h => ⟨hz, h⟩
  have hFcl : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), F z ∈ closure Ω := fun z hz => by
    refine ContinuousWithinAt.mem_closure_image
      ((hFc z hz).mono ball_subset_closedBall) ?_
    rwa [closure_ball _ (by norm_num)]
  have hGc : ContinuousOn G (closedBall 0 1) :=
    ((hFc.congr hGF).union_of_isClosed ((hq.mono hout).congr hGq) isClosed_closedBall
      (isClosed_closedBall.sdiff isOpen_ball)).mono hsplit
  have hGi : InjOn G (closedBall 0 1) := fun z hz w hw e => by
    by_cases hz' : z ∈ closedBall (0 : ℂ) (1 / 2) <;> by_cases hw' : w ∈ closedBall (0 : ℂ) (1 / 2)
    · exact hFi hz' hw' (by rwa [hGF hz', hGF hw'] at e)
    · rw [hGF hz', hGq (hAout w ⟨hw, hw'⟩)] at e
      exact absurd (e ▸ hFcl z hz') (hdisj _ (hmemA w ⟨hw, hw'⟩))
    · rw [hGF hw', hGq (hAout z ⟨hz, hz'⟩)] at e
      exact absurd (e ▸ hFcl w hw') (hdisj _ (hmemA z ⟨hz, hz'⟩))
    · rw [hGq (hAout z ⟨hz, hz'⟩), hGq (hAout w ⟨hw, hw'⟩)] at e
      exact hi (hout (hAout z ⟨hz, hz'⟩)) (hout (hAout w ⟨hw, hw'⟩)) e
  have hGs : G '' sphere 0 1 = sphere 0 1 := by
    conv_rhs => rw [← hs]
    refine (hGq.mono fun z hz => ?_).image_eq
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_closedBall_zero_iff.2 hz.le,
      fun h => absurd (mem_ball_zero_iff.1 h) (by rw [hz]; norm_num)⟩
  refine ⟨G, ⟨hGc, hGi⟩, ?_, hGq⟩
  rw [← ball_union_sphere, image_union, hGs,
    image_ball_eq_of_image_sphere hGc hGi continuousOn_id (injOn_id _) (by rw [hGs, image_id]),
    image_id]

/-- An embedded disc has a parametrisation that runs along a given collar of its rim on the outer
half. -/
theorem IsDiscMap.exists_collared {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g : ℂ → Y}
    (hg : IsDiscMap g) {c : Circle × ℝ → Y} (hc : ContinuousOn c (univ ×ˢ Ico 0 1))
    (hci : InjOn c (univ ×ˢ Ico 0 1)) (hcm : MapsTo c (univ ×ˢ Ico 0 1) (g '' closedBall 0 1))
    (hc0 : range (fun u => c (u, 0)) = g '' sphere 0 1) :
    ∃ G : ℂ → Y, IsDiscMap G ∧ G '' closedBall 0 1 = g '' closedBall 0 1 ∧
      G '' sphere 0 1 = g '' sphere 0 1 ∧
      ∀ (u : Circle) (r : ℝ), r ∈ Icc (1 / 2) 1 → G (r • (u : ℂ)) = c (u, 1 - r) := by
  classical
  let dir : ℂ → Circle := fun z => if h : z = 0 then 1 else
    ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) h)⟩
  let p : ℂ → Circle × ℝ := fun z => (dir z, 1 - ‖z‖)
  have hp : MapsTo p (closedBall 0 1 \ {0}) (univ ×ˢ Ico 0 1) := fun z hz =>
    ⟨mem_univ _, sub_nonneg.2 (mem_closedBall_zero_iff.1 hz.1),
      sub_lt_self _ (norm_pos_iff.2 hz.2)⟩
  have hdir : ∀ z ≠ (0 : ℂ), (dir z : ℂ) = ‖z‖⁻¹ • z := fun z hz => by simp [dir, hz]
  have hpc : ContinuousOn p (closedBall 0 1 \ {0}) := by
    refine ContinuousOn.prodMk ?_ (by fun_prop)
    refine (Topology.IsInducing.subtypeVal (t := sphere (0 : ℂ) 1)).continuousOn_iff.2 ?_
    refine ((continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 hz.2).smul
      continuousOn_id).congr fun z hz => hdir z hz.2
  have hpi : InjOn p (closedBall 0 1 \ {0}) := fun z hz w hw e => by
    have h1 : ‖z‖ = ‖w‖ := by linarith [congrArg Prod.snd e]
    have h2 := congrArg (fun u : Circle => (u : ℂ)) (congrArg Prod.fst e)
    simp only [p, hdir z hz.2, hdir w hw.2, h1] at h2
    exact smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 hw.2)) h2
  set k := invFunOn g (closedBall 0 1)
  have hk : ContinuousOn k (g '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn
  have hki : InjOn k (g '' closedBall 0 1) := fun a ha b hb e => by
    rw [← invFunOn_eq ha, ← invFunOn_eq hb]
    exact congrArg g e
  have hcp : MapsTo (c ∘ p) (closedBall 0 1 \ {0}) (g '' closedBall 0 1) := hcm.comp hp
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 \ {0} := fun z hz =>
    ⟨sphere_subset_closedBall hz, ne_zero_of_mem_unit_sphere ⟨z, hz⟩⟩
  have hrad : ∀ (u : Circle) (r : ℝ), 0 < r → p (r • (u : ℂ)) = (u, 1 - r) := fun u r hr => by
    have hn : ‖r • (u : ℂ)‖ = r := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have h0 : r • (u : ℂ) ≠ 0 := smul_ne_zero hr.ne' (Circle.coe_ne_zero u)
    refine Prod.ext (Subtype.ext ?_) ?_
    · show (dir (r • (u : ℂ)) : ℂ) = u
      rw [hdir _ h0, hn, inv_smul_smul₀ hr.ne']
    · show 1 - ‖r • (u : ℂ)‖ = 1 - r
      rw [hn]
  have hqs : (k ∘ c ∘ p) '' sphere 0 1 = sphere 0 1 := by
    have : (c ∘ p) '' sphere 0 1 = g '' sphere 0 1 := by
      rw [← hc0]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨dir z, congrArg c (by simp [p, mem_sphere_zero_iff_norm.1 hz])⟩
      · rintro _ ⟨u, rfl⟩
        exact ⟨(u : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe u),
          congrArg c (by simpa using hrad u 1 one_pos)⟩
    rw [image_comp, this]
    exact hg.injOn.invFunOn_image sphere_subset_closedBall
  obtain ⟨G, hG, hGr, hGq⟩ := exists_discMap_eqOn_outer (q := k ∘ c ∘ p)
    (hk.comp (hc.comp hpc hp) hcp) (hki.comp (hci.comp hpi hp) hcp)
    (fun z hz => invFunOn_mem (hcp hz)) hqs
  have hGm : MapsTo G (closedBall 0 1) (closedBall 0 1) :=
    mapsTo_iff_image_subset.2 hGr.subset
  refine ⟨g ∘ G, hg.comp hG hGm, by rw [image_comp, hGr], ?_, fun u r hr => ?_⟩
  · rw [image_comp]
    refine congrArg (g '' ·) ((hGq.mono fun z hz => ?_).image_eq.trans hqs)
    exact ⟨sphere_subset_closedBall hz, fun h =>
      absurd (mem_ball_zero_iff.1 h) (by rw [mem_sphere_zero_iff_norm.1 hz]; norm_num)⟩
  · have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have hn : ‖r • (u : ℂ)‖ = r := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
    have hmem : r • (u : ℂ) ∈ closedBall (0 : ℂ) 1 \ ball 0 (1 / 2) :=
      ⟨mem_closedBall_zero_iff.2 (hn.trans_le hr.2),
        fun h => (mem_ball_zero_iff.1 h).not_ge (hn.symm ▸ hr.1)⟩
    rw [comp_apply, hGq hmem, comp_apply, comp_apply, hrad u r hr0]
    exact invFunOn_eq (hcm ⟨mem_univ _, by linarith [hr.2], by linarith⟩)

end Canon

end
