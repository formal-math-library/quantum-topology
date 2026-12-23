import Canon.Skein.Teichmuller.Decorated.Sanity

noncomputable section
open Set unitInterval CombinatorialTriangulation PuncturedSurface
open PuncturedSurface.DecoratedIdealTriangulation
namespace SkeinTeichmullerDecoratedSanity
open TorusTriangulation
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : PuncturedSurface 𝓝 F}

/-- A coordinate of a point of the standard triangle is at most `1`.

See more: kashaev-quantization-teichmuller, §1.3, unnumbered (Fig. 4).
Catalogue: qt-not-labelling-of-punctures-and-ideal-arcs-around-a-decorated-tri. -/
theorem coord_le_one {v : Fin 3 → ℝ} (hv : v ∈ stdSimplex ℝ (Fin 3)) (k : Fin 3) : v k ≤ 1 := by
  have h := Finset.single_le_sum (fun i _ => hv.1 i) (Finset.mem_univ k)
  rw [hv.2] at h
  exact h

/-- Two distinct coordinates of a point of the standard triangle sum to at most `1`.

See more: kashaev-quantization-teichmuller, §1.3, unnumbered (Fig. 4).
Catalogue: qt-not-labelling-of-punctures-and-ideal-arcs-around-a-decorated-tri. -/
theorem add_le_one_of_ne {v : Fin 3 → ℝ} (hv : v ∈ stdSimplex ℝ (Fin 3)) {j k : Fin 3}
    (hjk : j ≠ k) : v j + v k ≤ 1 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({j, k} : Finset (Fin 3))) (fun i _ _ => hv.1 i)
  rw [Finset.sum_pair hjk, hv.2] at h
  exact h

/-- A point `triangleEdge i t` of a side has all coordinates below `c` exactly when `1 - t`, `t`
and `0` are below `c`.

See more: kashaev-quantization-teichmuller, §1.3, unnumbered (Fig. 4).
Catalogue: qt-not-labelling-of-punctures-and-ideal-arcs-around-a-decorated-tri. -/
theorem triangleEdge_lt_iff (i : Fin 3) (t : I) (c : ℝ) :
    (∀ j, (triangleEdge i t).1 j < c) ↔ 1 - (t : ℝ) < c ∧ (t : ℝ) < c ∧ 0 < c := by
  have cover : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
  have a1 : ∀ i : Fin 3, i + 1 ≠ i := by decide
  have a2 : ∀ i : Fin 3, i + 2 ≠ i := by decide
  have a3 : ∀ i : Fin 3, i + 2 ≠ i + 1 := by decide
  constructor
  · intro h
    have h0 := h i
    have h1 := h (i + 1)
    have h2 := h (i + 2)
    simp [triangleEdge, a1 i, a2 i, a3 i, (a1 i).symm] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩ j
    rcases cover i j with h | h | h <;> rw [h] <;>
      simpa [triangleEdge, a1 i, a2 i, a3 i, (a1 i).symm]

/-- Points glued by an ideal realization have all their coordinates below `c` together (the
gluing reverses the parameter of a side, which swaps its two nonzero coordinates).

See more: kashaev-quantization-teichmuller, §1.3, unnumbered (Fig. 4).
Catalogue: qt-not-labelling-of-punctures-and-ideal-arcs-around-a-decorated-tri. -/
theorem toFun_lt_iff {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (T : Δ.IdealRealization X) (c : ℝ) {p q : Δ.CutSurface} (h : T.toFun p = T.toFun q) :
    (∀ j, p.2.1.1 j < c) ↔ ∀ j, q.2.1.1 j < c := by
  have hr := (T.apply_eq_iff p q).1 h
  clear h
  induction hr with
  | rel x y hxy =>
    obtain ⟨-, -, i, j, t, -, -, -, hx, -, hy⟩ := hxy
    rw [hx, hy, triangleEdge_lt_iff, triangleEdge_lt_iff, unitInterval.coe_symm_eq]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨by linarith, by linarith, h2⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A decorated triangle `decoratedFace f` is a continuous map of the ideal triangle into `S`.

See more: kashaev-quantization-teichmuller, §1.3, unnumbered (Fig. 4).
Catalogue: qt-not-labelling-of-punctures-and-ideal-arcs-around-a-decorated-tri. -/
theorem continuous_decoratedFace (τ : S.DecoratedIdealTriangulation)
    (f : τ.triangulation.1.Face) : Continuous (τ.decoratedFace f) := by
  unfold DecoratedIdealTriangulation.decoratedFace
  refine τ.triangulation.2.toFun.continuous.comp (continuous_sigmaMk.comp ?_)
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
  exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)

open Filter in
/-- Under the source's hypotheses (an ideal triangulation of `S = S̄ ∖ P`, `S̄` compact, here a
`PuncturedSurface`, which is compact and Hausdorff), the corner `k` of the decorated triangle
`decoratedFace t` is a puncture, for the source's `k_t`: as the coordinate `k` tends to `1`, the
decorated triangle tends to a puncture. `𝓝` is written `nhds`,
No hypothesis beyond the source's is bound.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (Fig. 4).
Catalogue: qt-not-labelling-of-punctures-and-ideal-arcs-around-a-decorated-tri. -/
theorem tendsto_decoratedFace_puncture (τ : S.DecoratedIdealTriangulation) :
    ∀ t k, ∃ p ∈ S.punctures, Tendsto (fun x => (τ.decoratedFace t x : F))
      (comap (·.1.1 k) (nhds 1)) (nhds p) := by
  classical
  intro t k
  have := S.compactSpace
  have := S.t2Space
  set g : ↥idealTriangle → F := fun x => (τ.decoratedFace t x : F) with hg
  set L := comap (fun x : ↥idealTriangle => x.1.1 k) (nhds (1 : ℝ)) with hL
  have hgc : Continuous g := continuous_subtype_val.comp (continuous_decoratedFace τ t)
  have hnc : ∀ y : F, MapClusterPt y L g → y ∈ S.punctures := by
    intro y hy
    by_contra hyP
    have hyS : y ∈ S.carrier := by simpa [PuncturedSurface.carrier] using hyP
    obtain ⟨w, hw⟩ := τ.triangulation.2.isQuotientMap.surjective ⟨y, hyS⟩
    obtain ⟨j0, hj0⟩ := Finite.exists_max (fun j => w.2.1.1 j)
    have hw1 : w.2.1.1 j0 < 1 := lt_of_le_of_ne (coord_le_one w.2.1.2 j0) (w.2.2 j0)
    obtain ⟨c, hc1, hwc⟩ : ∃ c < 1, ∀ j, w.2.1.1 j < c :=
      ⟨(w.2.1.1 j0 + 1) / 2, by linarith, fun j => by linarith [hj0 j]⟩
    have hpre : τ.triangulation.2.toFun ⁻¹' (τ.triangulation.2.toFun '' {z | ∀ j, z.2.1.1 j < c})
        = {z | ∀ j, z.2.1.1 j < c} := by
      ext z
      constructor
      · rintro ⟨z', hz', e⟩
        exact (toFun_lt_iff τ.triangulation.2 c e).1 hz'
      · intro hz
        exact ⟨z, hz, rfl⟩
    have hUo : IsOpen (τ.triangulation.2.toFun '' {z | ∀ j, z.2.1.1 j < c}) := by
      rw [← τ.triangulation.2.isQuotientMap.isOpen_preimage, hpre, Set.ofPred_forall]
      have hc : Continuous fun z : τ.triangulation.1.CutSurface => z.2.1.1 :=
        continuous_sigma fun _ => continuous_subtype_val.comp continuous_subtype_val
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt ((continuous_apply j).comp hc) continuous_const
    have hSo : IsOpen S.carrier := S.punctures.finite_toSet.isClosed.isOpen_compl
    have hV := hSo.isOpenMap_subtype_val _ hUo
    have hyV : y ∈ Subtype.val '' (τ.triangulation.2.toFun '' {z | ∀ j, z.2.1.1 j < c}) :=
      ⟨⟨y, hyS⟩, ⟨w, hwc, hw⟩, rfl⟩
    have hev : ∀ᶠ x in L,
        g x ∉ Subtype.val '' (τ.triangulation.2.toFun '' {z | ∀ j, z.2.1.1 j < c}) := by
      filter_upwards [preimage_mem_comap (Ioi_mem_nhds hc1)] with x hx
      rintro ⟨z, hz, hzx⟩
      obtain ⟨v, hv, hvk⟩ := decoratedFace_vertex τ t x
      have hzg : z = τ.decoratedFace t x := Subtype.ext hzx
      have hmem : τ.triangulation.2.toFun ⟨t, v⟩ ∈
          τ.triangulation.2.toFun '' {z | ∀ j, z.2.1.1 j < c} := by
        rw [← hv, ← hzg]
        exact hz
      rw [← mem_preimage, hpre] at hmem
      have h' : v.1.1 (τ.cornerVertex t k) < c := hmem _
      rw [hvk] at h'
      have hx' : c < x.1.1 k := hx
      linarith
    obtain ⟨x, hx1, hx2⟩ :=
      ((mapClusterPt_iff_frequently.1 hy _ (hV.mem_nhds hyV)).and_eventually hev).exists
    exact hx2 hx1
  have : L.NeBot := by
    refine comap_neBot fun s hs => ?_
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hs
    have hr0 : 0 < min ε 1 / 2 := by positivity
    have hr1 : min ε 1 / 2 < ε := by linarith [min_le_left ε 1]
    have hr2 : min ε 1 / 2 ≤ 1 / 2 := by linarith [min_le_right ε 1]
    refine ⟨⟨⟨fun j => if j = k then 1 - min ε 1 / 2 else min ε 1 / 4, fun j => ?_, ?_⟩,
      fun j => ?_⟩, hsub ?_⟩
    · dsimp only
      split_ifs <;> linarith
    · rw [Fin.sum_univ_three]
      fin_cases k <;> simp <;> ring
    · dsimp only
      split_ifs <;> intro h <;> linarith
    · show (if k = k then 1 - min ε 1 / 2 else min ε 1 / 4) ∈ Metric.ball 1 ε
      rw [if_pos rfl, Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
  obtain ⟨q, hq⟩ := exists_clusterPt_of_compactSpace (map g L)
  have hqP : q ∈ S.punctures := hnc q hq
  refine ⟨q, hqP, ?_⟩
  rw [tendsto_nhds]
  intro s hs hqs
  obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hd⟩ :=
    SeparatedNhds.of_finset_finset {q} (S.punctures.erase q) (by simp)
  have hV' : IsOpen (U₁ ∩ s) := hU₁.inter hs
  have hqV' : q ∈ U₁ ∩ s := ⟨h1 (by simp), hqs⟩
  have hd' : Disjoint (U₁ ∩ s) U₂ := hd.mono_left inter_subset_left
  have hK : ((U₁ ∩ s) ∪ U₂)ᶜᶜ ∈ map g L := by
    refine (hV'.union hU₂).isClosed_compl.isCompact.compl_mem_sets fun y hy => ?_
    have hn : ¬ ClusterPt y (map g L) := by
      intro hcl
      have hyP := hnc y hcl
      apply hy
      by_cases hyq : y = q
      · exact Or.inl (hyq ▸ hqV')
      · exact Or.inr (h2 (by simp [hyq, hyP]))
    rw [ClusterPt, Filter.not_neBot] at hn
    rw [hn]
    exact Filter.mem_bot
  rw [compl_compl, mem_map, hL, mem_comap] at hK
  obtain ⟨t0, ht0, hsub⟩ := hK
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht0
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hR : {x : ↥idealTriangle | x.1.1 k ∈ Metric.ball 1 (min ε 1)} ∈ L :=
    preimage_mem_comap (Metric.ball_mem_nhds 1 hε')
  have hRsub : g '' {x : ↥idealTriangle | x.1.1 k ∈ Metric.ball 1 (min ε 1)} ⊆
      (U₁ ∩ s) ∪ U₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hsub (hball (Metric.ball_subset_ball (min_le_left ε 1) hx))
  have hRc : IsPreconnected {x : ↥idealTriangle | x.1.1 k ∈ Metric.ball 1 (min ε 1)} := by
    have hι : Topology.IsInducing (fun x : ↥idealTriangle => x.1.1) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    rw [← hι.isPreconnected_image]
    have himg : (fun x : ↥idealTriangle => x.1.1) ''
        {x : ↥idealTriangle | x.1.1 k ∈ Metric.ball 1 (min ε 1)} =
        {v | v ∈ stdSimplex ℝ (Fin 3) ∧ (∀ j, v j ≠ 1) ∧ v k ∈ Metric.ball 1 (min ε 1)} := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1.2, x.2, hx⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨⟨v, h1⟩, h2⟩, h3, rfl⟩
    rw [himg]
    refine Convex.isPreconnected ?_
    intro v hv w hw a b ha hb hab
    have hs := convex_stdSimplex ℝ (Fin 3) hv.1 hw.1 ha hb hab
    have hk : (a • v + b • w) k ∈ Metric.ball 1 (min ε 1) := by
      simpa using convex_ball (1 : ℝ) (min ε 1) hv.2.2 hw.2.2 ha hb hab
    have hlt : (a • v + b • w) k < 1 := by
      have hv1 : v k < 1 := lt_of_le_of_ne (coord_le_one hv.1 k) (hv.2.1 k)
      have hw1 : w k < 1 := lt_of_le_of_ne (coord_le_one hw.1 k) (hw.2.1 k)
      simpa using convex_Iio (1 : ℝ) hv1 hw1 ha hb hab
    refine ⟨hs, fun j => ?_, hk⟩
    by_cases hj : j = k
    · subst hj
      exact hlt.ne
    · have hsum := add_le_one_of_ne hs hj
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hk
      have := min_le_right ε 1
      intro h
      linarith
  rcases (hRc.image g hgc.continuousOn).subset_or_subset hV' hU₂ hd' hRsub with hin | hin
  · filter_upwards [hR] with x hx
    exact (hin ⟨x, hx, rfl⟩).2
  · exfalso
    obtain ⟨x, hx1, hx2⟩ :=
      ((mapClusterPt_iff_frequently.1 hq _ (hV'.mem_nhds hqV')).and_eventually hR).exists
    exact Set.disjoint_left.1 hd' hx1 (hin ⟨x, hx2, rfl⟩)

end SkeinTeichmullerDecoratedSanity
end
