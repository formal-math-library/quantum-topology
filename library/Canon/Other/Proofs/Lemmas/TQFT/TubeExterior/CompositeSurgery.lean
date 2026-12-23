import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Relation

/-!
# Surgery inside the first factor of a composite

Surgery inside a bordism, relative to its collars, is surgery inside every composite with it as
first factor: the gluing map is continued by the identity on the second factor.

## Main results

* `Canon.Bordism.IsSurgeryAlong.exists_comp`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

open Canon.Manifold

variable {X Y Z : ClosedOrientedManifold 2} {W W' : Bordism X Y} {ι : Type*}
  {τ : ι → Circle × ℂ → W.carrier} {σ : ι → Circle × ℂ → W'.carrier} {ψ : W.carrier → W'.carrier}

/-- A local diffeomorphism carries neighbourhoods onto neighbourhoods. -/
private theorem map_nhds_of_isLocalDiffeomorphAt {E H M E' H' N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  rw [Filter.map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) hΦ), hΦ hx]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hx

namespace IsSurgeryAlong

/-- Surgery inside a bordism is surgery inside its composite with a second one, by the gluing map
continued with the identity. -/
theorem exists_comp (h : W.IsSurgeryAlong W' τ σ ψ) (V : Bordism Y Z) :
    ∃ ψ' : (W.comp V).carrier → (W'.comp V).carrier,
      (W.comp V).IsSurgeryAlong (W'.comp V) (W.compTubes V τ) (W'.compTubes V σ) ψ' ∧
      (∀ w ∈ coresExterior τ,
        ψ' ((W.gluing V).inl w) = (W'.gluing V).inl (ψ w)) ∧
      ∀ v, ψ' ((W.gluing V).inr v) = (W'.gluing V).inr v := by
  have hg := h.gluing
  set G := W.gluing V
  set G' := W'.gluing V
  have hfin : Finite ι := hg.link.finite
  set C := ⋃ i, coreCircle (τ i) with hC
  set C' := ⋃ i, coreCircle (σ i) with hC'
  have hzero : ∀ y, ψ (W.outCollar (y, 0)) = W'.outCollar (y, 0) := fun y =>
    (h.comp_outCollar y).self_of_nhds
  have hnotC : ∀ y, W.outCollar (y, 0) ∉ C := fun y =>
    W.outCollar_zero_mem_coresExterior h.range_subset y
  -- the continued map
  let Ψ : G.Space → G'.Space := G.desc (G'.inl ∘ ψ) G'.inr
    fun y => (congrArg G'.inl (hzero y)).trans (G'.inl_collar_zero y)
  have hCclosed : IsClosed C := isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hg.link.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  -- the cores in the composites
  set D : Set G.Space := ⋃ i, coreCircle (W.compTubes V τ i) with hD
  set D' : Set G'.Space := ⋃ i, coreCircle (W'.compTubes V σ i) with hD'
  have hDinl : ∀ w, G.inl w ∈ D ↔ w ∈ C := fun w => by
    simp only [hD, hC, mem_iUnion, coreCircle, mem_range, compTubes]
    exact exists_congr fun i => exists_congr fun z => G.inl_injective.eq_iff
  have hDinl' : ∀ w, G'.inl w ∈ D' ↔ w ∈ C' := fun w => by
    simp only [hD', hC', mem_iUnion, coreCircle, mem_range, compTubes]
    exact exists_congr fun i => exists_congr fun z => G'.inl_injective.eq_iff
  have hDinr : ∀ v, G.inr v ∉ D := fun v hv => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hv
    exact G.inl_ne_inr (W.tube_mem_away₁ h.range_subset V i (z, 0)) hz
  have hDinr' : ∀ v, G'.inr v ∉ D' := fun v hv => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hv
    exact G'.inl_ne_inr (W'.tube_mem_away₁ h.range_newTube_subset V i (z, 0)) hz
  -- the map off the cores of the first factor
  have hsm : ∀ w ∉ C, ContMDiffAt (collarModel 2) (collarModel 2) ∞ ψ w := fun w hw =>
    hg.contMDiffOn.contMDiffAt (hCclosed.isOpen_compl.mem_nhds hw)
  have haway : ∀ w ∈ G.away₁, w ∉ C → ψ w ∈ G'.away₁ := fun w hw hwC ⟨y, hy⟩ =>
    hw ⟨y, hg.injOn (hnotC y) hwC ((hzero y).trans hy)⟩
  -- near the seam nothing changes
  have hseam : ∀ y, Ψ ∘ G.seam =ᶠ[𝓝 (y, (0 : ℝ))] G'.seam := fun y => by
    have ht : Tendsto (fun p : Y.carrier × ℝ => (p.1, halfLineMk (-p.2))) (𝓝 (y, (0 : ℝ)))
        (𝓝 (y, (0 : EuclideanHalfSpace 1))) := by
      have hc : Continuous fun p : Y.carrier × ℝ => (p.1, halfLineMk (-p.2)) :=
        continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd.neg)
      simpa [halfLineMk_of_nonpos le_rfl] using hc.tendsto (y, (0 : ℝ))
    filter_upwards [ht.eventually (h.comp_outCollar y)] with p hp
    simp only [comp_apply] at hp ⊢
    rcases le_total p.2 0 with h0 | h0
    · rw [G.seam_of_nonpos h0, G'.seam_of_nonpos h0]
      exact congrArg G'.inl hp
    · rw [G.seam_of_nonneg h0, G'.seam_of_nonneg h0]
      rfl
  have hseamDiffeo : ∀ q, Ψ ∘ G.seam =ᶠ[𝓝 q] G'.seam →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ Ψ (G.seam q) := fun q hq =>
    (G.isLocalDiffeomorph_seam q).of_comp_right
      ((G'.isLocalDiffeomorph_seam q).congr_of_eventuallyEq hq)
  have hinlSmooth : ∀ w ∈ G.away₁, w ∉ C →
      ContMDiffAt (collarModel 2) (collarModel 2) ∞ Ψ (G.inl w) := fun w hw hwC =>
    (G.isLocalDiffeomorphAt_inl hw).contMDiffAt_comp_iff_o.1
      ((G'.isLocalDiffeomorphAt_inl (haway w hw hwC)).contMDiffAt.comp w (hsm w hwC))
  have hinrDiffeo : ∀ v ∈ G.away₂,
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ Ψ (G.inr v) := fun v hv =>
    (G.isLocalDiffeomorphAt_inr hv).of_comp_right (G'.isLocalDiffeomorphAt_inr hv)
  -- every point is in one of the three places
  have hcases : ∀ p : G.Space, (∃ w ∈ G.away₁, G.inl w = p) ∨ (∃ v ∈ G.away₂, G.inr v = p) ∨
      ∃ y, G.seam (y, 0) = p := fun p => by
    rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · by_cases hw : w ∈ G.away₁
      · exact .inl ⟨w, hw, rfl⟩
      · obtain ⟨y, rfl⟩ := not_not.1 hw
        exact .inr (.inr ⟨y, by simp [G.inl_collar₁]⟩)
    · by_cases hv : v ∈ G.away₂
      · exact .inr (.inl ⟨v, hv, rfl⟩)
      · obtain ⟨y, rfl⟩ := not_not.1 hv
        exact .inr (.inr ⟨y, by simp [G.inr_collar₂]⟩)
  have hsmooth : ∀ p ∉ D, ContMDiffAt (collarModel 2) (collarModel 2) ∞ Ψ p := fun p hp => by
    rcases hcases p with ⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨y, rfl⟩
    · exact hinlSmooth w hw (mt (hDinl w).2 hp)
    · exact (hinrDiffeo v hv).contMDiffAt
    · exact (hseamDiffeo _ (hseam y)).contMDiffAt
  -- orientations
  have hinlOr : ∀ w ∈ G.away₁, w ∉ C → PreservesOrientationAt (W.compOrientation V)
      (W'.compOrientation V) Ψ (G.inl w) := fun w hw hwC => by
    have h1 : PreservesOrientationAt W.orientation (W'.compOrientation V) (Ψ ∘ G.inl) w :=
      (G'.preservesOrientationAt_inl (hc₁ := W'.isOrientationPreserving_gluing₁ V)
        (hc₂ := W'.isOrientationReversing_gluing₂ V) (haway w hw hwC)).comp
        (hg.orientation w fun i hi => hwC (mem_iUnion.2 ⟨i, hi⟩))
        ((G'.isLocalDiffeomorphAt_inl (haway w hw hwC)).mdifferentiableAt (by simp))
        ((hsm w hwC).mdifferentiableAt (by simp))
    exact (G.preservesOrientationAt_inl (hc₁ := W.isOrientationPreserving_gluing₁ V)
      (hc₂ := W.isOrientationReversing_gluing₂ V) hw).of_comp_right h1
      ((hinlSmooth w hw hwC).mdifferentiableAt (by simp))
      ((G.isLocalDiffeomorphAt_inl hw).mdifferentiableAt (by simp))
  have hinrOr : ∀ v ∈ G.away₂, PreservesOrientationAt (W.compOrientation V)
      (W'.compOrientation V) Ψ (G.inr v) := fun v hv =>
    (G.preservesOrientationAt_inr (hc₁ := W.isOrientationPreserving_gluing₁ V)
      (hc₂ := W.isOrientationReversing_gluing₂ V) hv).of_comp_right
      (G'.preservesOrientationAt_inr (hc₁ := W'.isOrientationPreserving_gluing₁ V)
        (hc₂ := W'.isOrientationReversing_gluing₂ V) hv)
      ((hinrDiffeo v hv).mdifferentiableAt (by simp))
      ((G.isLocalDiffeomorphAt_inr hv).mdifferentiableAt (by simp))
  have hseamOr : ∀ y, PreservesOrientationAt (W.compOrientation V) (W'.compOrientation V) Ψ
      (G.seam (y, 0)) := fun y => by
    have hc : Continuous fun q : Y.carrier × ℝ => W.outCollar (q.1, halfLineMk (-q.2)) :=
      W.isOpenEmbedding_outCollar.continuous.comp
        (continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd.neg))
    obtain ⟨U, hU, hUo, h0⟩ := eventually_nhds_iff.1 ((hseam y).and
      (hc.continuousAt.eventually_mem (hCclosed.isOpen_compl.mem_nhds
        (show W.outCollar (y, halfLineMk (-(0 : ℝ))) ∈ Cᶜ by
          simpa [halfLineMk_of_nonpos le_rfl] using hnotC y))))
    obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (f := fun t : ℝ => (y, t)) (x := 0) (hUo.mem_nhds h0))
    have hI : ∀ t ∈ Icc (-ε) 0, Ψ ∘ G.seam =ᶠ[𝓝 (y, t)] G'.seam := fun t ht =>
      eventuallyEq_of_mem (hUo.mem_nhds (hεU (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        exact ⟨ht.1, ht.2.trans hε.le⟩))) fun q hq => (hU q hq).1
    refine PreservesOrientationAt.of_isPreconnected (x := G.seam (y, -ε))
      ((isPreconnected_Icc (a := -ε) (b := 0)).image (fun t => G.seam (y, t))
        (G.continuous_seam.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun _ ⟨t, ht, e⟩ => e ▸ (hseamDiffeo _ (hI t ht)).contMDiffAt.of_le (by simp))
      (fun _ ⟨t, ht, e⟩ => e ▸ bijective_differential (hseamDiffeo _ (hI t ht)) (by simp))
      ⟨-ε, left_mem_Icc.2 (neg_nonpos.2 hε.le), rfl⟩ ?_
      ⟨0, right_mem_Icc.2 (neg_nonpos.2 hε.le), rfl⟩
    set w := W.outCollar (y, halfLineMk ε) with hwdef
    have hw : w ∈ G.away₁ := fun ⟨z, hz⟩ => by
      have := congrArg (halfLineCoord ∘ Prod.snd) (W.isOpenEmbedding_outCollar.injective hz)
      simp [hε.le] at this
      linarith
    have e : G.seam (y, -ε) = G.inl w := by
      rw [G.seam_of_nonpos (neg_nonpos.2 hε.le), neg_neg]
      rfl
    have hwC : w ∉ C := by
      have := (hU (y, -ε) (hεU (by simp [abs_of_pos hε]))).2
      simpa [neg_neg, hwdef] using this
    rw [e]
    exact hinlOr w hw hwC
  refine ⟨Ψ, ⟨⟨isFramedLinkTubes_compTubes V hg.link h.range_subset, fun i => ?_, fun i => ?_,
    fun i j hij => ?_, fun p hp => (hsmooth p hp).contMDiffWithinAt, ?_, ?_, fun p hp => ?_,
    fun i z x hx => congrArg G'.inl (hg.gluing i z x hx), fun p hp hb => ?_⟩,
    W.range_compTubes_subset h.range_subset V, W'.range_compTubes_subset h.range_newTube_subset V,
    fun x => (h.comp_inCollar x).mono fun p hp => congrArg G'.inl hp,
    fun z => Eventually.of_forall fun _ => rfl⟩, fun w _ => rfl, fun v => rfl⟩
  · have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (collarModel 2) ∞ (G'.inl ∘ σ i) :=
      fun p => (hg.newTube_isLocalDiffeomorph i p).comp _ _
        (G'.isLocalDiffeomorphAt_inl (W'.tube_mem_away₁ h.range_newTube_subset V i p))
    exact hl.isOpenEmbedding (G'.inl_injective.comp (hg.newTube_isOpenEmbedding i).injective)
  · exact fun p => (hg.newTube_isLocalDiffeomorph i p).comp _ _
      (G'.isLocalDiffeomorphAt_inl (W'.tube_mem_away₁ h.range_newTube_subset V i p))
  · exact disjoint_left.2 fun _ ⟨z, hz⟩ ⟨z', hz'⟩ => disjoint_left.1 (hg.newTube_disjoint hij)
      ⟨z, rfl⟩ ⟨z', G'.inl_injective (hz'.trans hz.symm)⟩
  · -- injectivity
    intro a ha b hb e
    rcases G.exists_inl_or_inr a with ⟨a', rfl⟩ | ⟨a', rfl⟩ <;>
      rcases G.exists_inl_or_inr b with ⟨b', rfl⟩ | ⟨b', rfl⟩
    · exact congrArg G.inl (hg.injOn (mt (hDinl a').2 ha) (mt (hDinl b').2 hb)
        (G'.inl_injective e))
    · obtain ⟨y, e1, e2⟩ := G'.inl_eq_inr_iff.1 e
      exact G.inl_eq_inr_iff.2 ⟨y, hg.injOn (mt (hDinl a').2 ha) (hnotC y)
        (e1.trans (hzero y).symm), e2⟩
    · obtain ⟨y, e1, e2⟩ := G'.inl_eq_inr_iff.1 e.symm
      exact (G.inl_eq_inr_iff.2 ⟨y, hg.injOn (mt (hDinl b').2 hb) (hnotC y)
        (e1.trans (hzero y).symm), e2⟩).symm
    · exact congrArg G.inr (G'.inr_injective e)
  · -- the image
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨p, hp, rfl⟩
      rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨v, rfl⟩
      · exact fun hm => (hg.image_compl.le (mem_image_of_mem ψ (mt (hDinl w).2 hp)))
          ((hDinl' (ψ w)).1 hm)
      · exact hDinr' v
    · rcases G'.exists_inl_or_inr p with ⟨w', rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := hg.image_compl.ge (mt (hDinl' w').2 hp)
        exact ⟨G.inl w, fun hm => hw ((hDinl w).1 hm), rfl⟩
      · exact ⟨G.inr v, hDinr v, rfl⟩
  · have hp' : p ∉ D := fun hm => (mem_iUnion.1 hm).elim hp
    rcases hcases p with ⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨y, rfl⟩
    · exact hinlOr w hw (mt (hDinl w).2 hp')
    · exact hinrOr v hv
    · exact hseamOr y
  · -- openness at the boundary
    have hp' : p ∉ D := fun hm => (mem_iUnion.1 hm).elim hp
    rcases hcases p with ⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨y, rfl⟩
    · have hwC := mt (hDinl w).2 hp'
      have h1 := Filter.map_mono (m := G'.inl) (hg.nhds_le_map w
        (fun i hi => hwC (mem_iUnion.2 ⟨i, hi⟩)) ((G.isBoundaryPoint_inl hw).1 hb))
      rw [map_nhds_of_isLocalDiffeomorphAt (G'.isLocalDiffeomorphAt_inl (haway w hw hwC)),
        Filter.map_map] at h1
      exact h1.trans_eq (by
        rw [show (G'.inl ∘ ψ) = Ψ ∘ G.inl from rfl, ← Filter.map_map,
          map_nhds_of_isLocalDiffeomorphAt (G.isLocalDiffeomorphAt_inl hw)]
        rfl)
    · exact (map_nhds_of_isLocalDiffeomorphAt (hinrDiffeo v hv)).ge
    · exact (map_nhds_of_isLocalDiffeomorphAt (hseamDiffeo _ (hseam y))).ge

end IsSurgeryAlong

end Canon.Bordism
