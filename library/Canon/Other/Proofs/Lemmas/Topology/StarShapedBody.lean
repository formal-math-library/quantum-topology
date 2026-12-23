import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Star-shaped bodies and the extent of compact sets

A star-shaped compact body in a normed space is carried to the unit ball by a homeomorphism of the
space, built from its gauge. A compact set lies in every closed convex set that holds its frontier.
-/

noncomputable section

open Metric Set Filter Topology
open scoped Pointwise

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A star-shaped compact body is carried to the unit ball by a homeomorphism of the space. -/
theorem exists_homeomorph_closedBall_of_starShaped {K : Set E} {c : E} (hK : IsCompact K)
    (hc : c ∈ interior K) (hstar : ∀ x ∈ K, ∀ s ∈ Ico (0 : ℝ) 1, c + s • (x - c) ∈ interior K) :
    ∃ ψ : E ≃ₜ E, ψ '' K = closedBall 0 1 := by
  classical
  set K₀ := Homeomorph.addLeft c ⁻¹' K with hK₀def
  have hK₀ : IsCompact K₀ := (Homeomorph.addLeft c).isCompact_preimage.2 hK
  have hint₀ : interior K₀ = Homeomorph.addLeft c ⁻¹' interior K :=
    ((Homeomorph.addLeft c).preimage_interior K).symm
  have hstar₀ : ∀ x ∈ K₀, ∀ s ∈ Ico (0 : ℝ) 1, s • x ∈ interior K₀ := fun x hx s hs => by
    rw [hint₀]
    simpa using hstar (c + x) hx s hs
  have hnhds : K₀ ∈ 𝓝 (0 : E) :=
    mem_interior_iff_mem_nhds.1 (by rw [hint₀]; simpa using hc)
  have habs : Absorbent ℝ K₀ := absorbent_nhds_zero hnhds
  have hzero : ∀ x, gauge K₀ x = 0 ↔ x = 0 := fun x =>
    gauge_eq_zero habs ((NormedSpace.isVonNBounded_iff ℝ).2 hK₀.isBounded)
  have hpos : ∀ {x}, x ≠ 0 → 0 < gauge K₀ x := fun hx =>
    (gauge_nonneg _).lt_of_ne fun h => hx ((hzero _).1 h.symm)
  have hsmul : ∀ {a : ℝ}, 0 ≤ a → ∀ x, gauge K₀ (a • x) = a * gauge K₀ x := fun ha x => by
    rw [gauge_smul_of_nonneg ha, smul_eq_mul]
  have hlt : ∀ x, gauge K₀ x < 1 ↔ x ∈ interior K₀ := by
    refine fun x => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b, hb, hb1, k, hk, rfl⟩ := exists_lt_of_gauge_lt habs h
      exact hstar₀ k hk b ⟨hb.le, hb1⟩
    · have ht : Tendsto (fun s : ℝ => s • x) (𝓝[>] 1) (𝓝 x) :=
        tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.smul continuous_const).tendsto' 1 x
          (one_smul ℝ x))
      obtain ⟨s, hs, hs1⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.1 h)).and
        self_mem_nhdsWithin).exists
      have hs0 : (0 : ℝ) < s := zero_lt_one.trans hs1
      refine lt_of_le_of_lt (gauge_le_of_mem (inv_nonneg.2 hs0.le) ?_) (inv_lt_one_of_one_lt₀ hs1)
      exact ⟨s • x, hs, inv_smul_smul₀ hs0.ne' x⟩
  have hle : ∀ x, gauge K₀ x ≤ 1 ↔ x ∈ K₀ := by
    refine fun x => ⟨fun h => ?_, fun hx => gauge_le_one_of_mem hx⟩
    refine hK₀.isClosed.mem_of_tendsto (b := 𝓝[<] (1 : ℝ)) (f := fun s : ℝ => s • x)
      (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.smul continuous_const).tendsto' 1 x
        (one_smul ℝ x))) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    refine interior_subset ((hlt _).1 ?_)
    rw [hsmul hs.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hs.1.le h) hs.2
  have hscale : ∀ {a : ℝ}, 0 < a → ∀ x,
      (gauge K₀ x < a ↔ a⁻¹ • x ∈ interior K₀) ∧ (gauge K₀ x ≤ a ↔ a⁻¹ • x ∈ K₀) :=
    fun ha x => by
      rw [← hlt, ← hle, hsmul (inv_nonneg.2 ha.le), inv_mul_lt_one₀ ha, inv_mul_le_one₀ ha]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hγ : Continuous (gauge K₀) := by
    refine OrderTopology.continuous_iff.2 fun a => ⟨?_, ?_⟩
    · rcases lt_trichotomy a 0 with ha | rfl | ha
      · convert isOpen_univ
        exact eq_univ_of_forall fun x => ha.trans_le (gauge_nonneg x)
      · convert isOpen_ne (x := (0 : E))
        ext x
        exact ⟨fun h hx => h.ne' ((hzero x).2 hx), hpos⟩
      · convert (hK₀.isClosed.preimage
          (continuous_const_smul a⁻¹ : Continuous fun x : E => a⁻¹ • x)).isOpen_compl
        ext x
        exact (not_le.symm.trans (not_congr (hscale ha x).2) :)
    · rcases le_or_gt a 0 with ha | ha
      · convert isOpen_empty
        exact eq_empty_of_forall_notMem fun x hx => (ha.trans (gauge_nonneg x)).not_gt hx
      · convert isOpen_interior.preimage
          (continuous_const_smul a⁻¹ : Continuous fun x : E => a⁻¹ • x)
        ext x
        exact (hscale ha x).1
  obtain ⟨R, hR, hKR⟩ := hK₀.isBounded.exists_pos_norm_le
  have hnorm : ∀ x, ‖x‖ ≤ R * gauge K₀ x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · have h := hKR _ ((hscale (hpos hx) x).2.1 le_rfl)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (gauge_nonneg _),
        inv_mul_le_iff₀ (hpos hx)] at h
      linarith
  -- a field of positive factors gives a continuous map
  have hcont : ∀ q b : E → ℝ, ContinuousOn q {x | x ≠ 0} → Continuous b → b 0 = 0 →
      (∀ x, ‖q x • x‖ ≤ b x) → Continuous fun x => q x • x := by
    intro q b hq hb hb0 hqb
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, smul_zero]
      exact squeeze_zero_norm hqb (hb.tendsto' 0 0 hb0)
    · exact (hq.smul continuousOn_id).continuousAt (isOpen_ne.mem_nhds hx)
  let ψ : E ≃ₜ E :=
    { toFun := fun x => (gauge K₀ x / ‖x‖) • x
      invFun := fun y => (‖y‖ / gauge K₀ y) • y
      left_inv := fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
          have hg := (hpos hx).ne'
          have h0 : 0 ≤ gauge K₀ x / ‖x‖ := div_nonneg (gauge_nonneg _) (norm_nonneg _)
          simp only [norm_smul, Real.norm_of_nonneg h0, hsmul h0, smul_smul]
          convert one_smul ℝ x using 2
          field_simp
      right_inv := fun y => by
        by_cases hy : y = 0
        · simp [hy]
        · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
          have hg := (hpos hy).ne'
          have h0 : 0 ≤ ‖y‖ / gauge K₀ y := div_nonneg (norm_nonneg _) (gauge_nonneg _)
          simp only [norm_smul, Real.norm_of_nonneg h0, hsmul h0, smul_smul]
          convert one_smul ℝ y using 2
          field_simp
      continuous_toFun := hcont _ (gauge K₀)
        (hγ.continuousOn.div continuous_norm.continuousOn fun x hx => norm_ne_zero_iff.2 hx)
        hγ (gauge_zero) fun x => by
          rcases eq_or_ne x 0 with rfl | hx
          · simp
          · rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (gauge_nonneg _),
              div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
      continuous_invFun := hcont _ (fun y => R * ‖y‖)
        (continuous_norm.continuousOn.div hγ.continuousOn fun x hx => (hpos hx).ne')
        (continuous_const.mul continuous_norm) (by simp) fun y => by
          rcases eq_or_ne y 0 with rfl | hy
          · simp
          · rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (gauge_nonneg _)]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
            rw [div_le_iff₀ (hpos hy)]
            exact hnorm y }
  have hψnorm : ∀ x, ‖ψ x‖ = gauge K₀ x := fun x => by
    change ‖(gauge K₀ x / ‖x‖) • x‖ = _
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (gauge_nonneg _),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
  refine ⟨(Homeomorph.addLeft c).symm.trans ψ, ?_⟩
  ext y
  rw [mem_closedBall_zero_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Homeomorph.trans_apply, hψnorm, hle]
    change c + (-c + x) ∈ K
    rwa [add_neg_cancel_left]
  · intro hy
    refine ⟨Homeomorph.addLeft c (ψ.symm y), ?_, by
      rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]⟩
    have : ψ.symm y ∈ K₀ := (hle _).1 (by rwa [← hψnorm, ψ.apply_symm_apply])
    exact this

/-- A non-zero linear functional has no local maximum. -/
theorem exists_apply_lt_of_mem_nhds {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {s : Set E} {y : E}
    (hs : s ∈ 𝓝 y) : ∃ z ∈ s, ℓ y < ℓ z := by
  obtain ⟨v, hv⟩ : ∃ v, 0 < ℓ v := by
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hℓ
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨-v, by simpa using h⟩
    · exact ⟨v, h⟩
  have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.add
      (continuous_id.smul continuous_const)).tendsto' 0 y (by simp))
  obtain ⟨t, ht', ht0⟩ := ((ht.eventually hs).and self_mem_nhdsWithin).exists
  refine ⟨_, ht', ?_⟩
  rw [map_add, map_smul, smul_eq_mul]
  exact lt_add_of_pos_right _ (mul_pos ht0 hv)

omit [NormedSpace ℝ E] in
/-- A preconnected set off the frontier of a closed set lies inside it or outside of it. -/
theorem subset_interior_or_subset_compl {S B : Set E} (hS : IsPreconnected S) (hB : IsClosed B)
    (h : ∀ y ∈ S, y ∉ frontier B) : S ⊆ interior B ∨ S ⊆ Bᶜ :=
  hS.subset_or_subset isOpen_interior hB.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) fun y hy =>
      or_iff_not_imp_right.2 fun hyB =>
        by_contra fun hi => h y hy ⟨subset_closure (not_not.1 hyB), hi⟩

/-- A compact set whose frontier lies in a closed convex set lies in that set. -/
theorem subset_of_frontier_subset [Nontrivial E] {B C : Set E} (hB : IsCompact B) (hC : Convex ℝ C)
    (hC' : IsClosed C) (hfr : frontier B ⊆ C) : B ⊆ C := by
  intro x hx
  by_contra hxC
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point hC hC' hxC
  obtain ⟨y, hy, hmax⟩ := hB.exists_isMaxOn ⟨x, hx⟩ f.continuous.continuousOn
  have hxy : f x ≤ f y := hmax hx
  have hyC : y ∉ C := fun h => by linarith [hfu y h]
  have hyi : y ∈ interior B := by
    by_contra h
    exact hyC (hfr ⟨subset_closure hy, h⟩)
  have hf : f ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ : (frontier B).Nonempty := by
      by_contra hne
      rcases frontier_eq_empty_iff.1 (not_nonempty_iff_eq_empty.1 hne) with h | h
      · simp [h] at hx
      · have := NormedSpace.noncompactSpace ℝ E
        exact noncompact_univ E (h ▸ hB)
    have := hfu z (hfr hz)
    simp at this hux
    linarith
  obtain ⟨z, hz, hlt⟩ := exists_apply_lt_of_mem_nhds hf (mem_interior_iff_mem_nhds.1 hyi)
  exact hlt.not_ge (hmax hz)

end Canon

end
