import Canon.Topology.ManifoldGraph.Overlap.Widening.SeamCount
import Canon.Topology.ManifoldGraph.Overlap.Widening.FurtherChecks2

open Set Topology

namespace ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- For a map continuous and injective on `[a, b]` into a Hausdorff space, the parameters of
`[a, b]` of a preconnected subset of the image form an order-connected set.
See more: none printed.
Catalogue: qt-def-manifold-graph. -/
theorem seam_preimage_ordConnected {X : Type*} [TopologicalSpace X] [T2Space X] {γ : ℝ → X}
    {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) {C : Set X}
    (hC : IsPreconnected C) (hCs : C ⊆ γ '' Icc a b) : (Icc a b ∩ γ ⁻¹' C).OrdConnected := by
  have hcont : Continuous ((Icc a b).domRestrict γ) := hγ.domRestrict
  have hinj : Function.Injective ((Icc a b).domRestrict γ) := fun u v h ↦ Subtype.ext (hi u.2 v.2 h)
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hemb := hcont.isClosedEmbedding hinj
  have h1 : (Icc a b).domRestrict γ '' ((Icc a b).domRestrict γ ⁻¹' C) = C := by
    refine image_preimage_eq_of_subset ?_
    intro y hy
    obtain ⟨u, hu, rfl⟩ := hCs hy
    exact ⟨⟨u, hu⟩, rfl⟩
  have h2 : IsPreconnected ((Icc a b).domRestrict γ ⁻¹' C) :=
    hemb.isInducing.isPreconnected_image.mp (by rw [h1]; exact hC)
  have h3 : IsPreconnected (Subtype.val '' ((Icc a b).domRestrict γ ⁻¹' C)) :=
    IsInducing.subtypeVal.isPreconnected_image.mpr h2
  have h4 : Subtype.val '' ((Icc a b).domRestrict γ ⁻¹' C) = Icc a b ∩ γ ⁻¹' C := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, hv⟩
    · rintro ⟨hu, hu'⟩
      exact ⟨⟨u, hu⟩, hu', rfl⟩
  rw [← h4]
  exact isPreconnected_iff_ordConnected.mp h3

/-- In a Hausdorff `M`, a point `p` of `Γ` that is not a vertex lies on an arc `γ` of a cell,
continuous and injective on `[-δ, δ]`, `γ 0 = p`, and near `p` the graph is `γ (-δ, δ)`.
See more: none printed; used for the manifold graph of Sikora–Westbury §3.2.
Catalogue: qt-def-manifold-graph. -/
theorem seam_arc [T2Space M] (Γ : ManifoldGraph I M) {p : M} (hps : p ∈ Γ.support)
    (hpV : p ∉ Γ.V) : ∃ γ : ℝ → M, ∃ δ > 0, γ 0 = p ∧ ContinuousOn γ (Icc (-δ) δ) ∧
      InjOn γ (Icc (-δ) δ) ∧ γ '' Icc (-δ) δ ⊆ Γ.support ∧
      ∃ U ∈ 𝓝 p, Γ.support ∩ U ⊆ γ '' Ioo (-δ) δ := by
  rcases hps with hps | hps
  · exact (hpV hps).elim
  obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.mp hps
  rcases c with i | k
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change Γ.edge i s ∉ Γ.V at hpV
    have hs' : s ∈ Ioo (0 : ℝ) 1 := by
      rcases seam_Icc_cases hs with rfl | rfl | h
      · exact (hpV (by simpa using Γ.edge_end_mem i false)).elim
      · exact (hpV (by simpa using Γ.edge_end_mem i true)).elim
      · exact h
    set δ : ℝ := min s (1 - s) / 2 with hδ
    have hm1 : min s (1 - s) ≤ s := min_le_left _ _
    have hm2 : min s (1 - s) ≤ 1 - s := min_le_right _ _
    have hm0 : 0 < min s (1 - s) := lt_min hs'.1 (by linarith [hs'.2])
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hW : Icc (s - δ) (s + δ) ⊆ Ioo 0 1 := fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hW' : ∀ u ∈ Icc (-δ) δ, s + u ∈ Ioo (0 : ℝ) 1 := fun u hu ↦
      hW ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨U, hU, hsU⟩ := Γ.seam_exists_nhds_support_subset_edge i hW hδ0
    refine ⟨fun u ↦ Γ.edge i (s + u), δ, hδ0,
      by show Γ.edge i (s + 0) = Γ.edge i s; rw [add_zero], ?_, ?_, ?_, U, hU, ?_⟩
    · refine (Γ.contMDiffOn_edge i).continuousOn.comp
        (continuous_const.add continuous_id).continuousOn ?_
      intro u hu
      exact ⟨(hW' u hu).1.le, (hW' u hu).2.le⟩
    · intro u hu v hv h
      have h' := Γ.seam_edge_injOn i (hW' u hu) (hW' v hv) h
      linarith
    · rintro y ⟨u, hu, rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨.inl i, s + u, ⟨(hW' u hu).1.le, (hW' u hu).2.le⟩, rfl⟩)
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := hsU hy
      exact ⟨t - s, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        by show Γ.edge i (s + (t - s)) = Γ.edge i t; congr 1; ring⟩
  · obtain ⟨U, hU, hsU⟩ := Γ.seam_exists_nhds_support_subset_loop k (s := s) (δ := 1 / 4)
      (by norm_num) (by norm_num)
    refine ⟨fun u ↦ Γ.loop k (s + u), 1 / 4, by norm_num,
      by show Γ.loop k (s + 0) = Γ.loop k s; rw [add_zero], ?_, ?_, ?_, U, hU, ?_⟩
    · exact ((Γ.contMDiff_loop k).continuous.comp
        (continuous_const.add continuous_id)).continuousOn
    · intro u hu v hv h
      have h' := Γ.seam_loop_injOn k (s - 1 / 2)
        (show s + u ∈ Ioo (s - 1 / 2) (s - 1 / 2 + 1) from
          ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (show s + v ∈ Ioo (s - 1 / 2) (s - 1 / 2 + 1) from
          ⟨by linarith [hv.1], by linarith [hv.2]⟩) h
      linarith
    · rintro y ⟨u, -, rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨.inr k, s + u, mem_univ _, rfl⟩)
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := hsU hy
      exact ⟨t - s, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        by show Γ.loop k (s + (t - s)) = Γ.loop k t; congr 1; ring⟩

/-- The germ `t ↦ edge i (1 - η t)` or `t ↦ edge i (η t)` (`0 < η < 1`) of an edge end is
injective on `[0, 1]`.
See more: none printed; helper for the manifold graph of Sikora–Westbury §3.2.
Catalogue: qt-def-manifold-graph. -/
theorem seam_germ_injOn (Γ : ManifoldGraph I M) (i : Fin Γ.nE) (b : Bool) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    InjOn (fun t ↦ Γ.edge i (if b then 1 - η * t else η * t)) (Icc 0 1) := by
  have hφ0 : (if b then 1 - η * 0 else η * 0) = (if b then (1 : ℝ) else 0) := by
    cases b <;> simp
  have hφI : ∀ u ∈ Ioc (0 : ℝ) 1, (if b then 1 - η * u else η * u) ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    have h1 : 0 < η * u := mul_pos hη0 hu.1
    have h2 : η * u < 1 := by nlinarith [hu.2]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨h1, h2⟩
    · simp only [if_true]
      exact ⟨by linarith, by linarith⟩
  have hφinj : ∀ u v : ℝ,
      (if b then 1 - η * u else η * u) = (if b then 1 - η * v else η * v) → u = v := by
    intro u v huv
    cases b
    · simp only [Bool.false_eq_true, if_false] at huv
      exact mul_left_cancel₀ hη0.ne' huv
    · simp only [if_true] at huv
      exact mul_left_cancel₀ hη0.ne' (by linarith)
  have hend : Γ.edge i (if b then 1 else 0) ∈ Γ.V := Γ.edge_end_mem i b
  intro t ht t' ht' h
  simp only at h
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rcases eq_or_lt_of_le ht'.1 with h0' | h0'
    · rw [← h0, ← h0']
    · exfalso
      rw [← h0, hφ0] at h
      exact Γ.cell_notMem (.inl i) _ (hφI t' ⟨h0', ht'.2⟩)
        (Or.inl (show Γ.edge i (if b then 1 - η * t' else η * t') ∈ Γ.V by rw [← h]; exact hend))
  · rcases eq_or_lt_of_le ht'.1 with h0' | h0'
    · exfalso
      rw [← h0', hφ0] at h
      exact Γ.cell_notMem (.inl i) _ (hφI t ⟨h0, ht.2⟩)
        (Or.inl (show Γ.edge i (if b then 1 - η * t else η * t) ∈ Γ.V by rw [h]; exact hend))
    · exact hφinj t t' (Γ.seam_edge_injOn i (hφI t ⟨h0, ht.2⟩) (hφI t' ⟨h0', ht'.2⟩) h)

/-- A parameter of the open germ of length `η` at an end, other than the end, is `1 - η u` or
`η u` for some `u ∈ (0, 1]`.
See more: none printed.
Catalogue: qt-def-manifold-graph. -/
theorem seam_germ_param {b : Bool} {η t : ℝ} (hη0 : 0 < η)
    (ht : t ∈ Icc (0 : ℝ) 1 ∩ Ioo ((if b then 1 else 0) - η) ((if b then 1 else 0) + η))
    (hte : t ≠ (if b then 1 else 0)) :
    ∃ u ∈ Ioc (0 : ℝ) 1, (if b then 1 - η * u else η * u) = t := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ht
  have hη := hη0.ne'
  cases b
  · simp only [Bool.false_eq_true, if_false] at h3 h4 hte ⊢
    have hpos : 0 < t := lt_of_le_of_ne h1 (Ne.symm hte)
    have he : η * (t / η) = t := by field_simp
    refine ⟨t / η, ⟨div_pos hpos hη0, ?_⟩, he⟩
    rw [div_le_one hη0]
    linarith
  · simp only [if_true] at h3 h4 hte ⊢
    have hlt : t < 1 := lt_of_le_of_ne h2 hte
    have he : η * ((1 - t) / η) = 1 - t := by field_simp
    refine ⟨(1 - t) / η, ⟨div_pos (by linarith) hη0, ?_⟩, by linarith⟩
    rw [div_le_one hη0]
    linarith

/-- The count at a seam point, in the form used by the seam lemma: `Γ₁` and `Γ₂` have the same
points off `R`; near the vertex `p` of `Γ₁`, `Γ₁ ∩ R` is the arc `f`, `Γ₂` is the arc `γ`, whose
negative side near `p` lies in `R` and whose positive side near `p` misses `R`. Then `p` is a
`2`-valent vertex of `Γ₁`.
See more: none printed; our lemma on the induced reduction of Sikora–Westbury §3.4.
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem seam_aux [T2Space M] (Γ₁ Γ₂ : ManifoldGraph I M) {R : Set M} {p : M} (hp : p ∈ Γ₁.V)
    (hs : Γ₁.support \ R = Γ₂.support \ R)
    {γ : ℝ → M} {δ : ℝ} (hδ : 0 < δ) (hγ0 : γ 0 = p) (hγc : ContinuousOn γ (Icc (-δ) δ))
    (hγi : InjOn γ (Icc (-δ) δ)) (hγs : γ '' Icc (-δ) δ ⊆ Γ₂.support)
    {U₂ : Set M} (hU₂ : U₂ ∈ 𝓝 p) (hsU₂ : Γ₂.support ∩ U₂ ⊆ γ '' Ioo (-δ) δ)
    {f : ℝ → M} (hf : ContinuousOn f (Icc 0 1)) (hf0 : f 0 = p) (hfi : InjOn f (Icc 0 1))
    (hfR : f '' Ioc 0 1 ⊆ R) (hfs : f '' Ioc 0 1 ⊆ Γ₁.support)
    {W₁ : Set M} (hW₁ : W₁ ∈ 𝓝 p) (hsW₁ : Γ₁.support ∩ R ∩ W₁ ⊆ insert p (f '' Ioc 0 1))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (-δ) 0) (hin : γ '' Ioc u₀ 0 ⊆ R)
    {W₃ : Set M} (hW₃ : W₃ ∈ 𝓝 p) (hout : ∀ v ∈ Ioc 0 δ, γ v ∈ W₃ → γ v ∉ R) :
    Γ₁.valence p = 2 := by
  have hg₀c : ContinuousOn (fun t ↦ γ (δ * t)) (Icc 0 1) :=
    hγc.comp (continuous_const.mul continuous_id).continuousOn fun t ht ↦
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  obtain ⟨a, ha, haW⟩ := seam_exists_Ioc_subset hg₀c (W := W₃)
    (by simp only [mul_zero, hγ0]; exact hW₃)
  set d : ℝ := δ * a with hd
  have hd0 : 0 < d := mul_pos hδ ha.1
  have hdδ : d < δ := by rw [hd]; nlinarith [ha.2]
  have hout' : ∀ v ∈ Ioc 0 d, γ v ∉ R := by
    intro v hv
    refine hout v ⟨hv.1, by linarith [hv.2]⟩ ?_
    have hva : v / δ ≤ a := by rw [div_le_iff₀ hδ]; linarith [hv.2]
    have := haW ⟨v / δ, ⟨div_pos hv.1 hδ, hva⟩, rfl⟩
    have e : δ * (v / δ) = v := by field_simp
    simp only [e] at this
    exact this
  have hdmem : ∀ t ∈ Icc (0 : ℝ) 1, d * t ∈ Icc (-δ) δ := fun t ht ↦
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hgc : ContinuousOn (fun t ↦ γ (d * t)) (Icc 0 1) :=
    hγc.comp (continuous_const.mul continuous_id).continuousOn fun t ht ↦ hdmem t ht
  have hg0 : (fun t ↦ γ (d * t)) 0 = p := by simp only [mul_zero, hγ0]
  have hgi : InjOn (fun t ↦ γ (d * t)) (Icc 0 1) := fun t ht t' ht' h ↦
    mul_left_cancel₀ hd0.ne' (hγi (hdmem t ht) (hdmem t' ht') h)
  have hgR : ∀ t ∈ Ioc (0 : ℝ) 1, γ (d * t) ∉ R := fun t ht ↦
    hout' (d * t) ⟨mul_pos hd0 ht.1, mul_le_of_le_one_right hd0.le ht.2⟩
  have hdisj : Disjoint (f '' Ioc 0 1) ((fun t ↦ γ (d * t)) '' Ioc 0 1) := by
    refine disjoint_left.mpr ?_
    rintro y ⟨t, ht, rfl⟩ ⟨t', ht', hyt⟩
    exact hgR t' ht' (by simp only at hyt; rw [hyt]; exact hfR ⟨t, ht, rfl⟩)
  have hgs : (fun t ↦ γ (d * t)) '' Ioc 0 1 ⊆ Γ₁.support := by
    rintro y ⟨t, ht, rfl⟩
    have h2 : γ (d * t) ∈ Γ₂.support \ R :=
      ⟨hγs ⟨d * t, hdmem t (Ioc_subset_Icc_self ht), rfl⟩, hgR t ht⟩
    rw [← hs] at h2
    exact h2.1
  have hA : IsClosed (γ '' Icc d δ) :=
    (isCompact_Icc.image_of_continuousOn (hγc.mono (Icc_subset_Icc (by linarith) le_rfl))).isClosed
  have hB : IsClosed (γ '' Icc (-δ) u₀) :=
    (isCompact_Icc.image_of_continuousOn
      (hγc.mono (Icc_subset_Icc le_rfl (by linarith [hu₀.2])))).isClosed
  have h0mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hpA : p ∉ γ '' Icc d δ := by
    rintro ⟨v, hv, hvp⟩
    have := hγi ⟨by linarith [hv.1], hv.2⟩ h0mem (hvp.trans hγ0.symm)
    linarith [hv.1]
  have hpB : p ∉ γ '' Icc (-δ) u₀ := by
    rintro ⟨v, hv, hvp⟩
    have := hγi ⟨hv.1, by linarith [hv.2, hu₀.2]⟩ h0mem (hvp.trans hγ0.symm)
    linarith [hv.2, hu₀.2]
  have hU : U₂ ∩ W₁ ∩ (γ '' Icc d δ)ᶜ ∩ (γ '' Icc (-δ) u₀)ᶜ ∈ 𝓝 p :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU₂ hW₁) (hA.isOpen_compl.mem_nhds hpA))
      (hB.isOpen_compl.mem_nhds hpB)
  refine Γ₁.seam_valence_eq_two hp hf hgc hf0 hg0 hfi hgi hdisj hfs hgs hU ?_
  rintro y ⟨hy1, ⟨⟨hyU₂, hyW₁⟩, hyA⟩, hyB⟩
  by_cases hyR : y ∈ R
  · rcases hsW₁ ⟨⟨hy1, hyR⟩, hyW₁⟩ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hy2 : y ∈ Γ₂.support := by
      have h2 : y ∈ Γ₁.support \ R := ⟨hy1, hyR⟩
      rw [hs] at h2
      exact h2.1
    obtain ⟨u, hu, rfl⟩ := hsU₂ ⟨hy2, hyU₂⟩
    rcases lt_trichotomy u 0 with hneg | hzero | hpos
    · exfalso
      by_cases hu₀' : u ≤ u₀
      · exact hyB ⟨u, ⟨hu.1.le, hu₀'⟩, rfl⟩
      · exact hyR (hin ⟨u, ⟨not_le.mp hu₀', hneg.le⟩, rfl⟩)
    · left
      rw [hzero, hγ0]
    · by_cases hud : d ≤ u
      · exact (hyA ⟨u, ⟨hud, hu.2.le⟩, rfl⟩).elim
      · right
        right
        have e : d * (u / d) = u := by field_simp
        refine ⟨u / d, ⟨div_pos hpos hd0, ?_⟩, by simp only [e]⟩
        rw [div_le_one hd0]
        exact (not_le.mp hud).le

/-- The sides of the arc `γ` of `Γ₂` at a seam point: if a germ `f` of `Γ₂ ∩ R` at `p` runs, at
its parameter `a`, through the negative side `γ u₀`, `u₀ < 0`, then `γ (u₀, 0]` lies in `R`, and
the positive side of `γ`, near `p`, misses `R`.
See more: none printed; our lemma on the induced reduction of Sikora–Westbury §3.4.
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem seam_side [T2Space M] (Γ₂ : ManifoldGraph I M) {R : Set M} {p : M} (hpR : p ∈ R)
    {γ : ℝ → M} {δ : ℝ} (hγ0 : γ 0 = p) (hγc : ContinuousOn γ (Icc (-δ) δ))
    (hγi : InjOn γ (Icc (-δ) δ)) (hγs : γ '' Icc (-δ) δ ⊆ Γ₂.support)
    {f : ℝ → M} (hf : ContinuousOn f (Icc 0 1)) (hf0 : f 0 = p) (hfi : InjOn f (Icc 0 1))
    (hfR : f '' Ioc 0 1 ⊆ R)
    {W : Set M} (hW : W ∈ 𝓝 p) (hsW : Γ₂.support ∩ R ∩ W ⊆ insert p (f '' Ioc 0 1))
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hfa : f '' Icc 0 a ⊆ γ '' Icc (-δ) δ)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (-δ) δ) (hγu₀ : γ u₀ = f a) (hneg : u₀ < 0) :
    γ '' Ioc u₀ 0 ⊆ R ∧ ∃ W₃ ∈ 𝓝 p, ∀ v ∈ Ioc 0 δ, γ v ∈ W₃ → γ v ∉ R := by
  have hδ : 0 < δ := by linarith [hu₀.1]
  have hIa : Icc 0 a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ha.2.le
  have hcon' : IsPreconnected (f '' Icc 0 a) := isPreconnected_Icc.image _ (hf.mono hIa)
  have hcon : IsPreconnected (f '' Ioc 0 a) :=
    isPreconnected_Ioc.image _ (hf.mono (Ioc_subset_Icc_self.trans hIa))
  have hA' := seam_preimage_ordConnected hγc hγi hcon' hfa
  have hA := seam_preimage_ordConnected hγc hγi hcon
    ((image_mono Ioc_subset_Icc_self).trans hfa)
  have h0mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have h0A' : (0 : ℝ) ∈ Icc (-δ) δ ∩ γ ⁻¹' (f '' Icc 0 a) :=
    ⟨h0mem, ⟨0, ⟨le_rfl, ha.1.le⟩, hf0.trans hγ0.symm⟩⟩
  have hu₀A' : u₀ ∈ Icc (-δ) δ ∩ γ ⁻¹' (f '' Icc 0 a) :=
    ⟨hu₀, ⟨a, ⟨ha.1.le, le_rfl⟩, hγu₀.symm⟩⟩
  have hu₀A : u₀ ∈ Icc (-δ) δ ∩ γ ⁻¹' (f '' Ioc 0 a) :=
    ⟨hu₀, ⟨a, ⟨ha.1, le_rfl⟩, hγu₀.symm⟩⟩
  have h0A : (0 : ℝ) ∉ Icc (-δ) δ ∩ γ ⁻¹' (f '' Ioc 0 a) := by
    rintro ⟨-, t, ht, htγ⟩
    have := hfi ⟨ht.1.le, ht.2.trans ha.2.le⟩ ⟨le_rfl, zero_le_one⟩
      (htγ.trans (hγ0.trans hf0.symm))
    exact ht.1.ne' this
  constructor
  · rintro y ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (-δ) δ ∩ γ ⁻¹' (f '' Icc 0 a) :=
      hA'.out' hu₀A' h0A' ⟨hu.1.le, hu.2⟩
    obtain ⟨t, ht, htu⟩ := hu'.2
    rw [← htu]
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, hf0]
      exact hpR
    · exact hfR ⟨t, ⟨h0, ht.2.trans ha.2.le⟩, rfl⟩
  · have hKc : IsClosed (f '' Icc a 1) :=
      (isCompact_Icc.image_of_continuousOn (hf.mono (Icc_subset_Icc ha.1.le le_rfl))).isClosed
    have hpK : p ∉ f '' Icc a 1 := by
      rintro ⟨t, ht, htp⟩
      have := hfi ⟨ha.1.le.trans ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (htp.trans hf0.symm)
      linarith [ht.1, ha.1]
    refine ⟨W ∩ (f '' Icc a 1)ᶜ, Filter.inter_mem hW (hKc.isOpen_compl.mem_nhds hpK), ?_⟩
    rintro v hv ⟨hvW, hvK⟩ hvR
    have hvmem : v ∈ Icc (-δ) δ := ⟨by linarith [hv.1], hv.2⟩
    have hvs : γ v ∈ Γ₂.support := hγs ⟨v, hvmem, rfl⟩
    rcases hsW ⟨⟨hvs, hvR⟩, hvW⟩ with h | ⟨t, ht, htv⟩
    · have := hγi hvmem h0mem (h.trans hγ0.symm)
      linarith [hv.1]
    · by_cases hta : a ≤ t
      · exact hvK ⟨t, ⟨hta, ht.2⟩, htv⟩
      · have hvA : v ∈ Icc (-δ) δ ∩ γ ⁻¹' (f '' Ioc 0 a) :=
          ⟨hvmem, ⟨t, ⟨ht.1, (not_le.mp hta).le⟩, htv⟩⟩
        exact h0A (hA.out' hu₀A hvA ⟨hneg.le, hv.1.le⟩)

end ManifoldGraph

namespace LabeledManifoldGraph

open ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H H₀ : Type*}
  [TopologicalSpace H] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H}
  {I₀ : ModelWithCorners ℝ E H₀} {M M₀ : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M₀] [ChartedSpace H₀ M₀] {Λ : Type*} {τ : Λ → Λ}

/-- The germ at an external vertex: for `T ⊂ M₀` with external vertices `B`, `x ∈ B`, and
`Γ ∩ j(M₀) = j(T)` along a topological embedding `j` (`M₀` Hausdorff), the image under `j` of the
one edge end of `T` at `x` is an arc `f` from `j x`, continuous and injective on `[0, 1]`, in
`Γ ∩ j(M₀)`, and near `j x` the set `Γ ∩ j(M₀)` is that arc.
See more: none printed; our lemma on the induced reduction of Sikora–Westbury §3.4.
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem seam_germ [T2Space M₀] {B : Set M₀} {β : M₀ → Λ} (T : WithBoundary I₀ M₀ τ B β)
    {x : M₀} (hx : x ∈ B) {j : M₀ → M} (hemb : IsEmbedding j)
    {Γ : LabeledManifoldGraph I M Λ τ} (h : IsRestriction j T.1 Γ) :
    ∃ f : ℝ → M, ContinuousOn f (Icc 0 1) ∧ f 0 = j x ∧ InjOn f (Icc 0 1) ∧
      f '' Ioc 0 1 ⊆ range j ∧ f '' Ioc 0 1 ⊆ Γ.support ∧
      ∃ W ∈ 𝓝 (j x), Γ.support ∩ range j ∩ W ⊆ insert (j x) (f '' Ioc 0 1) := by
  have hx' := hx
  rw [← T.ext_eq] at hx'
  obtain ⟨⟨⟨i, b⟩, hib⟩, huniq⟩ := Nat.card_eq_one_iff_exists.mp (T.valence_ext x hx'.1 hx'.2)
  obtain ⟨e, he, -⟩ := h.2.2
  obtain ⟨U₀, hU₀, hsU₀⟩ :=
    T.toManifoldGraph.seam_exists_nhds_support_subset_ends hx'.1 (δ := 1 / 4) (by norm_num)
  obtain ⟨W, hW, hWU⟩ :=
    Filter.mem_comap.mp (by rw [← hemb.isInducing.nhds_eq_comap x]; exact hU₀)
  have hφmem : ∀ t ∈ Icc (0 : ℝ) 1, (if b then 1 - 1 / 4 * t else 1 / 4 * t) ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    cases b
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp only [if_true]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsupp : ∀ t ∈ Icc (0 : ℝ) 1,
      j (T.edge i (if b then 1 - 1 / 4 * t else 1 / 4 * t)) ∈ Γ.support := by
    intro t ht
    have := e.mapsTo (Or.inr (mem_iUnion.mpr ⟨.inl i, _, hφmem t ht, rfl⟩) : T.edge i
      (if b then 1 - 1 / 4 * t else 1 / 4 * t) ∈ T.support)
    rw [he] at this
    exact this
  refine ⟨fun t ↦ j (T.edge i (if b then 1 - 1 / 4 * t else 1 / 4 * t)), ?_, ?_, ?_, ?_, ?_,
    W, hW, ?_⟩
  · refine hemb.continuous.comp_continuousOn
      ((T.contMDiffOn_edge i).continuousOn.comp ?_ hφmem)
    cases b
    · simp only [Bool.false_eq_true, if_false]
      fun_prop
    · simp only [if_true]
      fun_prop
  · show j (T.edge i (if b then 1 - 1 / 4 * 0 else 1 / 4 * 0)) = j x
    rw [show (if b then 1 - 1 / 4 * 0 else 1 / 4 * 0) = (if b then (1 : ℝ) else 0) by
      cases b <;> simp]
    exact congrArg j hib
  · exact fun t ht t' ht' h' ↦ T.toManifoldGraph.seam_germ_injOn i b (by norm_num)
      (by norm_num) ht ht' (hemb.injective h')
  · rintro y ⟨t, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro y ⟨t, ht, rfl⟩
    exact hsupp t (Ioc_subset_Icc_self ht)
  · rintro y ⟨⟨hyΓ, z, rfl⟩, hyW⟩
    have hz : j z ∈ Γ.support ∩ range j := ⟨hyΓ, z, rfl⟩
    rw [h.1] at hz
    obtain ⟨z', hz', hzz⟩ := hz
    obtain rfl := hemb.injective hzz
    rcases hsU₀ ⟨hz', hWU hyW⟩ with hzx | hz
    · exact Or.inl (congrArg j hzx)
    obtain ⟨i', hi'⟩ := mem_iUnion.mp hz
    obtain ⟨b', hb'⟩ := mem_iUnion.mp hi'
    obtain ⟨hib', t, ht, htz⟩ := mem_iUnion.mp hb'
    have hq := congrArg Subtype.val (huniq ⟨(i', b'), hib'⟩)
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    by_cases hte : t = (if b' then 1 else 0)
    · left
      rw [← htz, hte]
      exact congrArg j hib'
    · obtain ⟨u, hu, hφ⟩ := seam_germ_param (by norm_num : (0 : ℝ) < 1 / 4) ht hte
      right
      exact ⟨u, hu, by simp only [hφ, htz]⟩

/-- The seam lemma, pointwise and for one direction: in a Hausdorff `M`, for `T₁`, `T₂ ⊂ M₀` with
the same external vertices `B`, `Γ₁ ∩ j(M₀) = j(T₁)`, `Γ₂ ∩ j(M₀) = j(T₂)` (`IsRestriction`) and
`Γ₁`, `Γ₂` with the same points off `j(M₀)`: for `x ∈ B`, if `j x` is a vertex of `Γ₁`, it is a
vertex of `Γ₂`.
See more: none printed; our lemma on the induced reduction of Sikora–Westbury §3.4.
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem seam_mem_V_of_mem_V [T2Space M] {B : Set M₀} {β : M₀ → Λ}
    (T₁ T₂ : WithBoundary I₀ M₀ τ B β) {j : M₀ → M} {Γ₁ Γ₂ : LabeledManifoldGraph I M Λ τ}
    (h₁ : IsRestriction j T₁.1 Γ₁) (h₂ : IsRestriction j T₂.1 Γ₂)
    (hs : Γ₁.support \ range j = Γ₂.support \ range j) {x : M₀} (hx : x ∈ B)
    (hV : j x ∈ Γ₁.V) : j x ∈ Γ₂.V := by
  by_contra hV₂
  obtain ⟨e₂, he₂, -⟩ := h₂.2.2
  have hemb : IsEmbedding j := he₂ ▸ e₂.isSmoothEmbedding.isEmbedding
  have : T2Space M₀ := hemb.t2Space
  obtain ⟨f₁, hf₁c, hf₁0, hf₁i, hf₁R, hf₁s, W₁, hW₁, hsW₁⟩ := seam_germ T₁ hx hemb h₁
  obtain ⟨f₂, hf₂c, hf₂0, hf₂i, hf₂R, hf₂s, W₂, hW₂, hsW₂⟩ := seam_germ T₂ hx hemb h₂
  have hp₂ : j x ∈ Γ₂.support := by
    have hx' := hx
    rw [← T₂.ext_eq] at hx'
    have := e₂.mapsTo (Or.inl hx'.1 : x ∈ T₂.support)
    rw [he₂] at this
    exact this
  obtain ⟨γ, δ, hδ, hγ0, hγc, hγi, hγs, U₂, hU₂, hsU₂⟩ := Γ₂.toManifoldGraph.seam_arc hp₂ hV₂
  obtain ⟨a, ha, haU⟩ := seam_exists_Ioc_subset hf₂c (W := U₂) (by rw [hf₂0]; exact hU₂)
  have hfa : f₂ '' Icc 0 a ⊆ γ '' Ioo (-δ) δ := by
    rintro y ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨0, ⟨by linarith, hδ⟩, by rw [← h0, hf₂0, hγ0]⟩
    · exact hsU₂ ⟨hf₂s ⟨t, ⟨h0, ht.2.trans ha.2.le⟩, rfl⟩, haU ⟨t, ⟨h0, ht.2⟩, rfl⟩⟩
  obtain ⟨u₀, hu₀, hγu₀⟩ := hfa ⟨a, ⟨ha.1.le, le_rfl⟩, rfl⟩
  have hu₀0 : u₀ ≠ 0 := by
    rintro rfl
    have := hf₂i ⟨ha.1.le, ha.2.le⟩ ⟨le_rfl, zero_le_one⟩ (hγu₀.symm.trans (hγ0.trans hf₂0.symm))
    exact ha.1.ne' this
  have hpR : j x ∈ range j := ⟨x, rfl⟩
  rcases lt_or_gt_of_ne hu₀0 with hneg | hpos
  · obtain ⟨hin, W₃, hW₃, hout⟩ := Γ₂.toManifoldGraph.seam_side hpR hγ0 hγc hγi hγs hf₂c hf₂0
      hf₂i hf₂R hW₂ hsW₂ ha (hfa.trans (image_mono Ioo_subset_Icc_self))
      (Ioo_subset_Icc_self hu₀) hγu₀ hneg
    exact Γ₁.valence_ne_two _ hV (Γ₁.toManifoldGraph.seam_aux Γ₂.toManifoldGraph hV hs hδ hγ0
      hγc hγi hγs hU₂ hsU₂ hf₁c hf₁0 hf₁i hf₁R hf₁s hW₁ hsW₁ ⟨hu₀.1, hneg⟩ hin hW₃ hout)
  · have hneg' : ∀ u ∈ Icc (-δ) δ, -u ∈ Icc (-δ) δ := fun u hu ↦
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hγ0' : (fun u ↦ γ (-u)) 0 = j x := by simp only [neg_zero, hγ0]
    have hγc' : ContinuousOn (fun u ↦ γ (-u)) (Icc (-δ) δ) :=
      hγc.comp continuous_neg.continuousOn hneg'
    have hγi' : InjOn (fun u ↦ γ (-u)) (Icc (-δ) δ) := fun u hu v hv h ↦
      neg_inj.mp (hγi (hneg' u hu) (hneg' v hv) h)
    have hγs' : (fun u ↦ γ (-u)) '' Icc (-δ) δ ⊆ Γ₂.support := by
      rintro y ⟨u, hu, rfl⟩
      exact hγs ⟨-u, hneg' u hu, rfl⟩
    have hsU₂' : Γ₂.support ∩ U₂ ⊆ (fun u ↦ γ (-u)) '' Ioo (-δ) δ := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := hsU₂ hy
      exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp only [neg_neg]⟩
    have hfa' : f₂ '' Icc 0 a ⊆ (fun u ↦ γ (-u)) '' Icc (-δ) δ := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := hfa hy
      exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp only [neg_neg]⟩
    have hγu₀' : (fun u ↦ γ (-u)) (-u₀) = f₂ a := by simp only [neg_neg, hγu₀]
    obtain ⟨hin, W₃, hW₃, hout⟩ := Γ₂.toManifoldGraph.seam_side hpR hγ0' hγc' hγi' hγs' hf₂c
      hf₂0 hf₂i hf₂R hW₂ hsW₂ ha hfa' ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩ hγu₀'
      (by linarith)
    exact Γ₁.valence_ne_two _ hV (Γ₁.toManifoldGraph.seam_aux Γ₂.toManifoldGraph hV hs hδ hγ0'
      hγc' hγi' hγs' hU₂ hsU₂' hf₁c hf₁0 hf₁i hf₁R hf₁s hW₁ hsW₁
      ⟨by linarith [hu₀.2], by linarith⟩ hin hW₃ hout)

/-- The seam lemma of an induced reduction (for `ReductionRule.InducesAlong`, Hausdorff form):
in a Hausdorff `M`, under `IsRestriction j S.lhs.1 Γ`,
`IsRestriction j T.1 Γ'` and `AgreesOff (range j) Γ Γ'`,
`Γ'.V ∩ j(∂M₀) = Γ.V ∩ j(∂M₀)`. Only the first clause of `AgreesOff` (the same points off
`j(M₀)`) is used. Without `[T2Space M]` the statement is not claimed.
See more: none printed; our lemma on the induced reduction of Sikora–Westbury §3.4.
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem ReductionRule.vertices_inter_image_boundary_eq_of_t2 [T2Space M] {R : Type*} [Zero R]
    (S : ReductionRule I₀ M₀ τ R) (T : WithBoundary I₀ M₀ τ S.B S.β) {j : M₀ → M}
    {Γ Γ' : LabeledManifoldGraph I M Λ τ} (hΓ : IsRestriction j S.lhs.1 Γ)
    (hΓ' : IsRestriction j T.1 Γ') (hag : AgreesOff (range j) Γ Γ') :
    Γ'.V ∩ j '' I₀.boundary M₀ = Γ.V ∩ j '' I₀.boundary M₀ := by
  refine (S.vertices_inter_image_boundary_eq_iff T hΓ hΓ').mpr fun x hx ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact seam_mem_V_of_mem_V T S.lhs hΓ' hΓ hag.1.symm hx h
  · exact seam_mem_V_of_mem_V S.lhs T hΓ hΓ' hag.1 hx h

/-- An induced reduction `Γ →ˢ Σ rᵢ Γᵢ` along `j` (`ReductionRule.InducesAlong`), in a Hausdorff
`M`, has each summand graph `Γᵢ` with the vertices of `Γ` on the seam: its clause for the
summands holds with `Γᵢ.V ∩ j(∂M₀) = Γ.V ∩ j(∂M₀)` added
(`ReductionRule.vertices_inter_image_boundary_eq_of_t2`).
See more: none printed; our lemma on the induced reduction of Sikora–Westbury §3.4.
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem ReductionRule.InducesAlong.vertices_inter_image_boundary_eq_of_t2 [T2Space M]
    [FiniteDimensional ℝ E] {R : Type*} [AddCommMonoid R] {B' : Set M} {β' : M → Λ}
    {S : ReductionRule I₀ M₀ τ R} {φ : OrientationFlavor} {o₀ : φ.Data I₀ M₀} {o : φ.Data I M}
    {j : M₀ → M} {Γ : WithBoundary I M τ B' β'} {Y : LinearManifoldGraph I M τ R B' β'}
    (h : S.InducesAlong φ o₀ o j Γ Y) :
    ∃ ρ : (Quot fun P Q : WithBoundary I₀ M₀ τ S.B S.β ↦ P.Isotopic Q.1) →
        Quot fun G G' : WithBoundary I M τ B' β' ↦ G.Isotopic G'.1,
      (∀ q, S.rhs q ≠ 0 → ∃ (P : WithBoundary I₀ M₀ τ S.B S.β) (Γ' : WithBoundary I M τ B' β'),
        Quot.mk _ P = q ∧ Quot.mk _ Γ' = ρ q ∧ IsRestriction j P.1 Γ'.1 ∧
          AgreesOff (range j) Γ.1 Γ'.1 ∧
          Γ'.V ∩ j '' I₀.boundary M₀ = Γ.V ∩ j '' I₀.boundary M₀) ∧
      Y = Finsupp.mapDomain ρ S.rhs := by
  obtain ⟨-, hΓ, -, ρ, hρ, hY⟩ := h
  refine ⟨ρ, fun c hc ↦ ?_, hY⟩
  obtain ⟨T, Γ', h1, h2, h3, h4⟩ := hρ c hc
  exact ⟨T, Γ', h1, h2, h3, h4, S.vertices_inter_image_boundary_eq_of_t2 T hΓ h3 h4⟩

end LabeledManifoldGraph
