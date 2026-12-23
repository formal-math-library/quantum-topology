import Canon.Other.Proofs.Lemmas.Topology.CircleEulerCap
import Canon.Other.Proofs.Lemmas.Topology.Plane.CompactUnions
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies

/-!
# The outside of a closed disc retracts onto its rim

Inversion about the centre of an embedded closed disc turns the outside, with infinity, into the
inside of a second Jordan curve, which is again a disc; radial projection from the image of
infinity retracts it onto the curve.

## Main results

* `Canon.exists_retraction_compl_disc`
-/

noncomputable section

open Set Metric Function Bornology Topology

namespace Canon

/-- The plane without an embedded open disc retracts onto the rim of the disc. -/
theorem exists_retraction_compl_disc {F : ℂ → ℂ} (hc : ContinuousOn F (closedBall 0 1))
    (hi : InjOn F (closedBall 0 1)) (ho : IsOpen (F '' ball 0 1)) :
    ∃ r : ℂ → ℂ, ContinuousOn r (F '' ball 0 1)ᶜ ∧
      MapsTo r (F '' ball 0 1)ᶜ (F '' sphere 0 1) ∧ ∀ x ∈ F '' sphere 0 1, r x = x := by
  set D := F '' ball 0 1 with hD
  set U := (F '' closedBall 0 1)ᶜ with hU
  set a := F 0
  have haD : a ∈ D := mem_image_of_mem _ (mem_ball_self one_pos)
  have hK : IsCompact (F '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn hc
  have hUc : IsPreconnected U := isPreconnected_compl_image_convex (convex_closedBall _ _)
    (isCompact_closedBall _ _) (by simp [interior_closedBall]) hc hi
  have hUo : IsOpen U := hK.isClosed.isOpen_compl
  let γ : Circle → ℂ := fun z => F z
  have hγm : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  have hγ : Continuous γ := hc.comp_continuous continuous_subtype_val fun z =>
    sphere_subset_closedBall (hγm z)
  have hγi : Injective γ := fun z w h => Subtype.ext
    (hi (sphere_subset_closedBall (hγm z)) (sphere_subset_closedBall (hγm w)) h)
  have hSD : ∀ x ∈ F '' sphere 0 1, x ∉ D ∧ x ∉ U := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, fun h => h (mem_image_of_mem _ (sphere_subset_closedBall hz))⟩
    rintro ⟨w, hw, he⟩
    exact (mem_ball_zero_iff.1 hw).ne
      (hi (ball_subset_closedBall hw) (sphere_subset_closedBall hz) he ▸
        mem_sphere_zero_iff_norm.1 hz)
  have hcases : ∀ x, x ∈ D ∨ x ∈ U ∨ x ∈ F '' sphere 0 1 := fun x => by
    by_cases h : x ∈ F '' closedBall 0 1
    · rw [← ball_union_sphere, image_union] at h
      exact h.elim Or.inl fun h => Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 ho a haD
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall a
  -- the inversion and the curve it gives
  let φ : ℂ → ℂ := fun x => (x - a)⁻¹
  let ρ : ℂ → ℂ := fun w => w⁻¹ + a
  have hρφ : ∀ x, ρ (φ x) = x := fun x => by simp [ρ, φ]
  have hφρ : ∀ w, φ (ρ w) = w := fun w => by simp [ρ, φ]
  have hγa : ∀ z, γ z - a ≠ 0 := fun z h =>
    (hSD (γ z) (mem_image_of_mem _ (hγm z))).1 (sub_eq_zero.1 h ▸ haD)
  let δ : Circle → ℂ := fun z => φ (γ z)
  have hδ : Continuous δ := (hγ.sub continuous_const).inv₀ hγa
  have hδi : Injective δ := fun z w h => hγi ((hρφ _).symm.trans ((congrArg ρ h).trans (hρφ _)))
  have hδr : ∀ w, w ∈ range δ ↔ w ≠ 0 ∧ ρ w ∈ F '' sphere 0 1 := fun w => by
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨inv_ne_zero (hγa z), by rw [hρφ]; exact mem_image_of_mem _ (hγm z)⟩
    · rintro ⟨-, z, hz, he⟩
      exact ⟨⟨z, hz⟩, show φ (F z) = w by rw [he, hφρ]⟩
  have h0 : (0 : ℂ) ∉ range δ := fun h => ((hδr 0).1 h).1 rfl
  -- the two sides of that curve
  let V : Set ℂ := {w | w = 0 ∨ ρ w ∈ U}
  let A : Set ℂ := {w | w ≠ 0 ∧ ρ w ∈ D}
  have hρc : ContinuousOn ρ {0}ᶜ := fun w hw =>
    ((continuousAt_inv₀ hw).add continuousAt_const).continuousWithinAt
  have hAo : IsOpen A := hρc.isOpen_inter_preimage isOpen_compl_singleton ho
  have hfar : ∀ w : ℂ, w ≠ 0 → ‖w‖ * (|R| + 1) < 1 → ρ w ∈ U := fun w hw hlt h => by
    have h1 := mem_closedBall_iff_norm.1 (hR h)
    simp only [ρ, add_sub_cancel_right, norm_inv] at h1
    have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h3 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ h2.ne'
    nlinarith [le_abs_self R, mul_le_mul_of_nonneg_left (h1.trans (le_abs_self R)) h2.le]
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · refine Filter.mem_of_superset
        (ball_mem_nhds 0 (inv_pos.2 (by positivity : (0 : ℝ) < |R| + 1))) fun v hv => ?_
      rw [mem_ball_zero_iff, ← one_div, lt_div_iff₀ (by positivity)] at hv
      exact (em (v = 0)).imp id fun hv0 => hfar v hv0 hv
    · exact Filter.mem_of_superset ((hρc.isOpen_inter_preimage isOpen_compl_singleton hUo).mem_nhds
        ⟨hw0, hw.resolve_left hw0⟩) fun v hv => Or.inr hv.2
  have hVA : Disjoint V A := disjoint_left.2 fun w hV hA => by
    obtain ⟨z, hz, he⟩ := hA.2
    exact hV.elim hA.1 fun h => h ⟨z, ball_subset_closedBall hz, he⟩
  have hVb : IsBounded V := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := ε⁻¹)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    rw [not_le] at hlt
    have hw0 : w ≠ 0 := fun e => by
      rw [e, norm_zero] at hlt
      exact (inv_pos.2 hε).not_gt hlt
    refine disjoint_left.1 hVA hw ⟨hw0, hεD ?_⟩
    simp only [ρ, mem_ball_iff_norm, add_sub_cancel_right, norm_inv]
    exact inv_lt_of_inv_lt₀ hε hlt
  have hVc : IsPreconnected V := by
    have himg : φ '' U = V \ {0} := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨Or.inr (by rwa [hρφ]), fun h => ?_⟩
        rw [mem_singleton_iff] at h
        have hxa : x = a := sub_eq_zero.1 (inv_eq_zero.1 h)
        exact hx (hxa ▸ mem_image_of_mem _ (mem_closedBall_self zero_le_one))
      · rintro ⟨hw, hw0⟩
        exact ⟨ρ w, hw.resolve_left hw0, hφρ w⟩
    have hsub : ContinuousOn φ U := fun x hx => by
      refine ((continuousAt_id.sub continuousAt_const).inv₀ fun h => ?_).continuousWithinAt
      exact hx ((sub_eq_zero.1 h : x = a) ▸ mem_image_of_mem _ (mem_closedBall_self zero_le_one))
    refine (himg ▸ hUc.image φ hsub).subset_closure sdiff_subset fun w hw => ?_
    rcases eq_or_ne w 0 with rfl | hw0
    · refine mem_closure_iff_nhds.2 fun t ht => ?_
      obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht (hVo.mem_nhds hw))
      refine ⟨(δ' / 2 : ℝ), ?_⟩
      have hmem : ((δ' / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) δ' := by
        simp [abs_of_pos hδ', half_lt_self hδ']
      exact ⟨(hball hmem).1, (hball hmem).2, by simp [hδ'.ne']⟩
    · exact subset_closure ⟨hw, hw0⟩
  -- it is a disc
  set Ω := connectedComponentIn (range δ)ᶜ 0
  have hΩV : Ω ⊆ V := isPreconnected_connectedComponentIn.subset_left_of_subset_union hVo hAo hVA
    (fun w hw => by
      by_cases hw0 : w = 0
      · exact Or.inl (Or.inl hw0)
      · rcases hcases (ρ w) with h | h | h
        · exact Or.inr ⟨hw0, h⟩
        · exact Or.inl (Or.inr h)
        · exact absurd ((hδr w).2 ⟨hw0, h⟩) (connectedComponentIn_subset _ _ hw))
    ⟨0, mem_connectedComponentIn h0, Or.inl rfl⟩
  have hVΩ : V ⊆ Ω := hVc.subset_connectedComponentIn (Or.inl rfl) fun w hw h =>
    hw.elim ((hδr w).1 h).1 fun hU' => (hSD _ ((hδr w).1 h).2).2 hU'
  obtain ⟨G, hGc, hGi, hGS, hGB, -⟩ :=
    exists_jordan_disc_of_isBounded hδ hδi h0 (hVb.subset hΩV)
  obtain ⟨z₀, hz₀, hz₀0⟩ : (0 : ℂ) ∈ G '' ball 0 1 := hGB ▸ mem_connectedComponentIn h0
  have hG : ∀ x ∈ Dᶜ, φ x ∈ G '' closedBall 0 1 ∧ φ x ≠ 0 := fun x hx => by
    have hxa : x - a ≠ 0 := fun h => hx (sub_eq_zero.1 h ▸ haD)
    refine ⟨?_, inv_ne_zero hxa⟩
    rw [← ball_union_sphere, image_union, hGS, hGB]
    rcases (hcases x).resolve_left hx with h | h
    · exact Or.inl (hVΩ (Or.inr (by rwa [hρφ])))
    · exact Or.inr ((hδr _).2 ⟨inv_ne_zero hxa, by rwa [hρφ]⟩)
  -- radial projection from the image of infinity
  set K : Set ℂ := closedBall (-z₀) 1
  have hK0 : K ∈ 𝓝 (0 : ℂ) := mem_nhds_iff.2
    ⟨ball (-z₀) 1, ball_subset_closedBall, isOpen_ball, by simpa using hz₀⟩
  have hKfr : frontier K = sphere (-z₀) 1 := frontier_closedBall _ one_ne_zero
  let inv := invFunOn G (closedBall 0 1)
  let π' : ℂ → ℂ := fun z => CircleMaps.radialProjection K (z - z₀) + z₀
  have hπ : ∀ z, z ≠ z₀ → π' z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    have := CircleMaps.radialProjection_mem (convex_closedBall (-z₀) 1)
      (isCompact_closedBall _ _) hK0 (sub_ne_zero.2 hz)
    rw [hKfr, mem_sphere_iff_norm, sub_neg_eq_add] at this
    exact mem_sphere_zero_iff_norm.2 this
  have hinv : ∀ x ∈ Dᶜ, inv (φ x) ∈ closedBall 0 1 ∧ inv (φ x) ≠ z₀ := fun x hx => by
    refine ⟨invFunOn_mem (hG x hx).1, fun h => (hG x hx).2 ?_⟩
    rw [← hz₀0, ← h, invFunOn_eq (hG x hx).1]
  have hout : ∀ z, z ≠ z₀ → G (π' z) ∈ range δ := fun z hz =>
    hGS ▸ mem_image_of_mem G (hπ z hz)
  refine ⟨fun x => ρ (G (π' (inv (φ x)))), ?_, fun x hx => ((hδr _).1 (hout _ (hinv x hx).2)).2,
    fun x hx => ?_⟩
  · have hφc : ContinuousOn φ Dᶜ := fun x hx => ((continuousAt_id.sub continuousAt_const).inv₀
      fun h => hx ((sub_eq_zero.1 h : x = a) ▸ haD)).continuousWithinAt
    have hπc : ContinuousOn π' {z₀}ᶜ :=
      ((CircleMaps.continuousOn_radialProjection (convex_closedBall (-z₀) 1)
        (isCompact_closedBall _ _) hK0).comp (continuousOn_id.sub continuousOn_const)
          fun z hz => sub_ne_zero.2 hz).add continuousOn_const
    have h1 : ContinuousOn (fun x => inv (φ x)) Dᶜ :=
      (continuousOn_invFunOn (isCompact_closedBall _ _) hGc hGi).comp hφc fun x hx => (hG x hx).1
    have h2 : ContinuousOn (fun x => G (π' (inv (φ x)))) Dᶜ :=
      (hGc.mono sphere_subset_closedBall).comp (hπc.comp h1 fun x hx => (hinv x hx).2)
        fun x hx => hπ _ (hinv x hx).2
    exact hρc.comp h2 fun x hx => ((hδr _).1 (hout _ (hinv x hx).2)).1
  · have hxD : x ∈ Dᶜ := (hSD x hx).1
    obtain ⟨w, hw, hwe⟩ : φ x ∈ G '' sphere 0 1 :=
      hGS.symm ▸ (hδr _).2 ⟨(hG x hxD).2, by rwa [hρφ]⟩
    have hiw : inv (φ x) = w :=
      hGi (hinv x hxD).1 (sphere_subset_closedBall hw) ((invFunOn_eq (hG x hxD).1).trans hwe.symm)
    have hfix : π' w = w := by
      simp only [π']
      rw [CircleMaps.radialProjection_of_mem (convex_closedBall (-z₀) 1) hK0 (by
        rw [hKfr, mem_sphere_iff_norm, sub_neg_eq_add, sub_add_cancel]
        exact mem_sphere_zero_iff_norm.1 hw), sub_add_cancel]
    show ρ (G (π' (inv (φ x)))) = x
    rw [hiw, hfix, hwe, hρφ]

end Canon

end
