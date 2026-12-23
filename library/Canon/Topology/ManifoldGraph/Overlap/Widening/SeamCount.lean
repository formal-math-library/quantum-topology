import Canon.Topology.ManifoldGraph.Overlap.Widening.SeamLocal


open Set Topology

namespace ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem seam_subset_of_isPreconnected {ι : Type*} [Finite ι] {s : Set M}
    (hs : IsPreconnected s) (hne : s.Nonempty) {C : ι → Set M} (hC : ∀ k, IsClosed (C k))
    (hsub : s ⊆ ⋃ k, C k) (hdis : ∀ k k', k ≠ k' → s ∩ (C k ∩ C k') = ∅) : ∃ k, s ⊆ C k := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hsub hy)
  have hv : IsClosed (⋃ k' ∈ ({k}ᶜ : Set ι), C k') :=
    (Set.toFinite _).isClosed_biUnion fun k' _ ↦ hC k'
  have h1 : s ⊆ C k ∪ ⋃ k' ∈ ({k}ᶜ : Set ι), C k' := by
    intro z hz
    obtain ⟨k', hk'⟩ := mem_iUnion.mp (hsub hz)
    by_cases h : k' = k
    · exact Or.inl (h ▸ hk')
    · exact Or.inr (mem_iUnion₂.mpr ⟨k', h, hk'⟩)
  have h2 : s ∩ (C k ∩ ⋃ k' ∈ ({k}ᶜ : Set ι), C k') = ∅ := by
    refine eq_empty_of_subset_empty fun z ⟨hz, hzk, hzv⟩ ↦ ?_
    obtain ⟨k', hk', hzk'⟩ := mem_iUnion₂.mp hzv
    have : z ∈ s ∩ (C k ∩ C k') := ⟨hz, hzk, hzk'⟩
    rwa [hdis k k' (fun h ↦ hk' h.symm)] at this
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hs (C k) _ (hC k) hv h1 h2 with h | h
  · exact ⟨k, h⟩
  · obtain ⟨k', hk', hyk'⟩ := mem_iUnion₂.mp (h hy)
    have : y ∈ s ∩ (C k ∩ C k') := ⟨hy, hk, hyk'⟩
    rw [hdis k k' (fun h ↦ hk' h.symm)] at this
    exact this.elim

theorem seam_exists_Ioc_subset {h : ℝ → M} (hh : ContinuousOn h (Icc 0 1)) {W : Set M}
    (hW : W ∈ 𝓝 (h 0)) : ∃ a ∈ Ioo (0 : ℝ) 1, h '' Ioc 0 a ⊆ W := by
  have hc := (hh 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin hW
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hc
  refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  have ht1 : t ≤ ε / 2 := ht.2.trans (min_le_left _ _)
  have ht2 : t ≤ 1 / 2 := ht.2.trans (min_le_right _ _)
  refine hsub ⟨?_, ⟨ht.1.le, by linarith⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  linarith

theorem seam_edge_end_eventually (Γ : ManifoldGraph I M) (i : Fin Γ.nE) (b : Bool) {W : Set M}
    (hW : W ∈ 𝓝 (Γ.edge i (if b then 1 else 0))) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - (if b then 1 else 0)| < ε → Γ.edge i t ∈ W := by
  have hmem : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  have hc := ((Γ.contMDiffOn_edge i).continuousOn _ hmem).preimage_mem_nhdsWithin hW
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hc
  exact ⟨ε, hε, fun t ht hte ↦ hsub ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hte, ht⟩⟩

theorem seam_param_mem_Ioo {b : Bool} {η t : ℝ} (hη : η < 1 / 2)
    (ht : t ∈ Icc (0 : ℝ) 1 ∩ Icc ((if b then 1 else 0) - η) ((if b then 1 else 0) + η))
    (hte : t ≠ (if b then 1 else 0)) : t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ht
  cases b
  · simp only [Bool.false_eq_true, if_false] at h3 h4 hte
    exact ⟨lt_of_le_of_ne h1 (Ne.symm hte), by linarith⟩
  · simp only [if_true] at h3 h4 hte
    exact ⟨by linarith, lt_of_le_of_ne h2 hte⟩

theorem seam_param_bool_eq {b b' : Bool} {η t : ℝ} (hη : η < 1 / 2)
    (ht : t ∈ Icc ((if b then (1 : ℝ) else 0) - η) ((if b then 1 else 0) + η))
    (ht' : t ∈ Icc ((if b' then (1 : ℝ) else 0) - η) ((if b' then 1 else 0) + η)) : b = b' := by
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨h3, h4⟩ := ht'
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 h2 h3 h4
  · rfl
  · exfalso
    linarith
  · exfalso
    linarith
  · rfl

theorem seam_germ_ordConnected (b : Bool) (η : ℝ) :
    (Icc (0 : ℝ) 1 ∩ Icc ((if b then 1 else 0) - η) ((if b then 1 else 0) + η) ∩
      {(if b then 1 else 0)}ᶜ).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  obtain ⟨⟨⟨hx1, hx2⟩, hx3, hx4⟩, hx5⟩ := hx
  obtain ⟨⟨⟨hy1, hy2⟩, hy3, hy4⟩, hy5⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
  cases b
  · simp only [Bool.false_eq_true, if_false, mem_compl_iff, mem_singleton_iff] at hx5 ⊢
    intro h
    exact hx5 (by linarith)
  · simp only [if_true, mem_compl_iff, mem_singleton_iff] at hy5 ⊢
    intro h
    exact hy5 (by linarith)

theorem seam_germ_inter_subset (Γ : ManifoldGraph I M) {p : M} {η : ℝ} (hη : η < 1 / 2)
    {i i' : Fin Γ.nE} {b b' : Bool} (hne : (i, b) ≠ (i', b'))
    (hib : Γ.edge i (if b then 1 else 0) = p) (hib' : Γ.edge i' (if b' then 1 else 0) = p) :
    Γ.edge i '' (Icc 0 1 ∩ Icc ((if b then 1 else 0) - η) ((if b then 1 else 0) + η)) ∩
      Γ.edge i' '' (Icc 0 1 ∩ Icc ((if b' then 1 else 0) - η) ((if b' then 1 else 0) + η)) ⊆
      {p} := by
  rintro y ⟨⟨t, ht, rfl⟩, ⟨t', ht', hyt'⟩⟩
  by_cases hte : t = (if b then 1 else 0)
  · have : Γ.edge i t = p := by rw [hte]; exact hib
    exact this
  by_cases hte' : t' = (if b' then 1 else 0)
  · have : Γ.edge i t = p := by rw [← hyt', hte']; exact hib'
    exact this
  have h1 := seam_param_mem_Ioo hη ht hte
  have h2 := seam_param_mem_Ioo hη ht' hte'
  obtain ⟨hc, hs⟩ := Γ.cell_inj (.inl i') (.inl i) t' t h2 h1 hyt'
  cases hc
  subst hs
  exact (hne (by rw [seam_param_bool_eq hη ht.2 ht'.2])).elim

theorem seam_germ_meets (Γ : ManifoldGraph I M) (i : Fin Γ.nE) (b : Bool) {η : ℝ} (hη : 0 < η)
    {W : Set M} (hW : W ∈ 𝓝 (Γ.edge i (if b then 1 else 0))) :
    ∃ t ∈ Icc (0 : ℝ) 1 ∩ Icc ((if b then 1 else 0) - η) ((if b then 1 else 0) + η) ∩
      {(if b then 1 else 0)}ᶜ, Γ.edge i t ∈ W := by
  obtain ⟨ε, hε, hsub⟩ := Γ.seam_edge_end_eventually i b hW
  set d : ℝ := min (ε / 2) (min η (1 / 2)) with hd
  have hd0 : 0 < d := lt_min (by linarith) (lt_min hη (by norm_num))
  have hd1 : d ≤ ε / 2 := min_le_left _ _
  have hd2 : d ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  cases b
  · refine ⟨d, ⟨⟨⟨hd0.le, by linarith⟩, by simp; linarith, by simp; linarith⟩, ?_⟩, ?_⟩
    · simp only [Bool.false_eq_true, if_false, mem_compl_iff, mem_singleton_iff]
      exact hd0.ne'
    · refine hsub d ⟨hd0.le, by linarith⟩ ?_
      simp only [Bool.false_eq_true, if_false, sub_zero, abs_of_pos hd0]
      linarith
  · refine ⟨1 - d, ⟨⟨⟨by linarith, by linarith⟩, by simp; linarith, by simp; linarith⟩, ?_⟩, ?_⟩
    · simp only [if_true, mem_compl_iff, mem_singleton_iff]
      intro h
      linarith
    · refine hsub (1 - d) ⟨by linarith, by linarith⟩ ?_
      simp only [if_true]
      rw [show 1 - d - 1 = -d by ring, abs_neg, abs_of_pos hd0]
      linarith

theorem seam_valence_eq_two [T2Space M] (Γ : ManifoldGraph I M) {p : M} (hp : p ∈ Γ.V)
    {f g : ℝ → M} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hf0 : f 0 = p) (hg0 : g 0 = p) (hfi : InjOn f (Icc 0 1)) (hgi : InjOn g (Icc 0 1))
    (hfg : Disjoint (f '' Ioc 0 1) (g '' Ioc 0 1))
    (hfs : f '' Ioc 0 1 ⊆ Γ.support) (hgs : g '' Ioc 0 1 ⊆ Γ.support)
    {U : Set M} (hU : U ∈ 𝓝 p)
    (hsU : Γ.support ∩ U ⊆ insert p (f '' Ioc 0 1 ∪ g '' Ioc 0 1)) :
    Γ.valence p = 2 := by
  classical
  have hev : ∀ q : Fin Γ.nE × Bool, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      Γ.edge q.1 (if q.2 then 1 else 0) = p → ∀ t ∈ Icc (0 : ℝ) 1 ∩
        Icc ((if q.2 then 1 else 0) - η) ((if q.2 then 1 else 0) + η), Γ.edge q.1 t ∈ U := by
    intro q
    by_cases hq : Γ.edge q.1 (if q.2 then 1 else 0) = p
    · obtain ⟨ε, hε, hsub⟩ := Γ.seam_edge_end_eventually q.1 q.2 (W := U) (by rw [hq]; exact hU)
      filter_upwards [Ioo_mem_nhdsGT hε] with η hη _ t ht
      refine hsub t ht.1 ?_
      rw [abs_lt]
      constructor <;> linarith [ht.2.1, ht.2.2, hη.2]
    · exact Filter.Eventually.of_forall fun η h ↦ (hq h).elim
  obtain ⟨η, hηU, hη⟩ := ((Filter.eventually_all.mpr hev).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hη0 : 0 < η := hη.1
  have hη1 : η < 1 / 2 := hη.2
  have hFc : IsClosed (f '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hf).isClosed
  have hGc : IsClosed (g '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hg).isClosed
  have hFG : ∀ y ∈ f '' Icc 0 1, y ∈ g '' Icc 0 1 → y = p := by
    rintro y ⟨t, ht, rfl⟩ ⟨t', ht', hyt⟩
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, hf0]
    rcases eq_or_lt_of_le ht'.1 with h0' | h0'
    · rw [← hyt, ← h0', hg0]
    · exact (hfg.ne_of_mem ⟨t, ⟨h0, ht.2⟩, rfl⟩ ⟨t', ⟨h0', ht'.2⟩, hyt⟩ rfl).elim
  have hfp : ∀ t ∈ Ioc (0 : ℝ) 1, f t ≠ p := fun t ht h ↦
    ht.1.ne' (hfi ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans hf0.symm))
  have hgp : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≠ p := fun t ht h ↦
    ht.1.ne' (hgi ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans hg0.symm))
  have hOp : ∀ (i : Fin Γ.nE) (b : Bool) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∩
      Icc ((if b then 1 else 0) - η) ((if b then 1 else 0) + η) ∩ {(if b then 1 else 0)}ᶜ →
      Γ.edge i t ≠ p := by
    intro i b t ht h
    exact Γ.cell_notMem (.inl i) t (seam_param_mem_Ioo hη1 ht.1 ht.2)
      (Or.inl (show Γ.edge i t ∈ Γ.V from h ▸ hp))
  have hside : ∀ (i : Fin Γ.nE) (b : Bool), Γ.edge i (if b then 1 else 0) = p →
      Γ.edge i '' (Icc 0 1 ∩ Icc ((if b then 1 else 0) - η) ((if b then 1 else 0) + η) ∩
        {(if b then 1 else 0)}ᶜ) ⊆ f '' Icc 0 1 ∨
      Γ.edge i '' (Icc 0 1 ∩ Icc ((if b then 1 else 0) - η) ((if b then 1 else 0) + η) ∩
        {(if b then 1 else 0)}ᶜ) ⊆ g '' Icc 0 1 := by
    intro i b hib
    refine isPreconnected_iff_subset_of_disjoint_closed.mp
      (((seam_germ_ordConnected b η).isPreconnected).image _
        ((Γ.contMDiffOn_edge i).continuousOn.mono fun t ht ↦ ht.1.1)) _ _ hFc hGc ?_ ?_
    · rintro y ⟨t, ht, rfl⟩
      have hy : Γ.edge i t ∈ Γ.support ∩ U :=
        ⟨Or.inr (mem_iUnion.mpr ⟨.inl i, t, ht.1.1, rfl⟩), hηU (i, b) hib t ht.1⟩
      rcases hsU hy with h | h
      · exact (hOp i b t ht h).elim
      · rcases h with ⟨t', ht', h'⟩ | ⟨t', ht', h'⟩
        · exact Or.inl ⟨t', Ioc_subset_Icc_self ht', h'⟩
        · exact Or.inr ⟨t', Ioc_subset_Icc_self ht', h'⟩
    · refine eq_empty_of_subset_empty fun y ⟨⟨t, ht, hty⟩, hyF, hyG⟩ ↦ ?_
      exact hOp i b t ht (hty.trans (hFG y hyF hyG))
  obtain ⟨U', hU', hsU'⟩ := Γ.seam_exists_nhds_support_subset_ends hp hη0
  let Cc : {q : Fin Γ.nE × Bool // Γ.edge q.1 (if q.2 then 1 else 0) = p} → Set M := fun k ↦
    Γ.edge k.1.1 '' (Icc 0 1 ∩ Icc ((if k.1.2 then 1 else 0) - η) ((if k.1.2 then 1 else 0) + η))
  let O : {q : Fin Γ.nE × Bool // Γ.edge q.1 (if q.2 then 1 else 0) = p} → Set M := fun k ↦
    Γ.edge k.1.1 '' (Icc 0 1 ∩ Icc ((if k.1.2 then 1 else 0) - η) ((if k.1.2 then 1 else 0) + η) ∩
      {(if k.1.2 then 1 else 0)}ᶜ)
  have hCc : ∀ k, IsClosed (Cc k) := fun k ↦
    ((isCompact_Icc.inter_right isClosed_Icc).image_of_continuousOn
      ((Γ.contMDiffOn_edge k.1.1).continuousOn.mono inter_subset_left)).isClosed
  have hCcd : ∀ k k', k ≠ k' → Cc k ∩ Cc k' ⊆ {p} := fun k k' hkk ↦
    Γ.seam_germ_inter_subset hη1
      (fun h ↦ hkk (Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))) k.2 k'.2
  have hCO : ∀ k, ∀ y ∈ Cc k, y ≠ p → y ∈ O k := by
    rintro k y ⟨t, ht, rfl⟩ hyp
    exact ⟨t, ⟨ht, fun h ↦ hyp (by rw [mem_singleton_iff.mp h]; exact k.2)⟩, rfl⟩
  have hcov : ∀ y ∈ Γ.support ∩ U', y ≠ p →
      ∃ k : {q : Fin Γ.nE × Bool // Γ.edge q.1 (if q.2 then 1 else 0) = p}, y ∈ Cc k := by
    intro y hy hyp
    rcases hsU' hy with h | h
    · exact (hyp h).elim
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨b, hb⟩ := mem_iUnion.mp hi
    obtain ⟨hib, t, ht, rfl⟩ := mem_iUnion.mp hb
    exact ⟨⟨(i, b), hib⟩, t, ⟨ht.1, Ioo_subset_Icc_self ht.2⟩, rfl⟩
  have harc : ∀ h : ℝ → M, ContinuousOn h (Icc 0 1) → h 0 = p → (∀ t ∈ Ioc (0 : ℝ) 1, h t ≠ p) →
      h '' Ioc 0 1 ⊆ Γ.support → ∃ a ∈ Ioo (0 : ℝ) 1, ∃ k, h '' Ioc 0 a ⊆ Cc k := by
    intro h hh hh0 hhp hhs
    obtain ⟨a, ha, haU⟩ := seam_exists_Ioc_subset hh (W := U') (by rw [hh0]; exact hU')
    have hsub1 : Ioc 0 a ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right ha.2.le
    have hcon : IsPreconnected (h '' Ioc 0 a) :=
      isPreconnected_Ioc.image _ (hh.mono (hsub1.trans Ioc_subset_Icc_self))
    obtain ⟨k, hk⟩ := seam_subset_of_isPreconnected hcon ⟨h a, a, ⟨ha.1, le_rfl⟩, rfl⟩ hCc
      (by
        rintro y ⟨t, ht, rfl⟩
        obtain ⟨k, hk⟩ := hcov (h t) ⟨hhs ⟨t, hsub1 ht, rfl⟩, haU ⟨t, ht, rfl⟩⟩ (hhp t (hsub1 ht))
        exact mem_iUnion.mpr ⟨k, hk⟩)
      (by
        intro k k' hkk
        refine eq_empty_of_subset_empty fun y ⟨⟨t, ht, hty⟩, hy⟩ ↦ ?_
        exact hhp t (hsub1 ht) (hty.trans (hCcd k k' hkk hy)))
    exact ⟨a, ha, k, hk⟩
  obtain ⟨a, ha, kf, hkf⟩ := harc f hf hf0 hfp hfs
  obtain ⟨a', ha', kg, hkg⟩ := harc g hg hg0 hgp hgs
  have hside' : ∀ k, O k ⊆ f '' Icc 0 1 ∨ O k ⊆ g '' Icc 0 1 := fun k ↦ hside k.1.1 k.1.2 k.2
  have hnear : ∀ k, ∀ h : ℝ → M, ∀ c : ℝ, ContinuousOn h (Icc 0 1) → h 0 = p → 0 < c → c < 1 →
      (∀ t ∈ Ioc (0 : ℝ) 1, h t ≠ p) → ∀ k₀, h '' Ioc 0 c ⊆ Cc k₀ → O k ⊆ h '' Icc 0 1 →
      k = k₀ := by
    intro k h c hh hh0 hc0 hc1 hhp k₀ hk₀ hOk
    have hpK : p ∉ h '' Icc c 1 := by
      rintro ⟨t, ht, htp⟩
      exact hhp t ⟨hc0.trans_le ht.1, ht.2⟩ htp
    have hKc : IsClosed (h '' Icc c 1) :=
      (isCompact_Icc.image_of_continuousOn (hh.mono (Icc_subset_Icc hc0.le le_rfl))).isClosed
    obtain ⟨t, ht, htW⟩ := Γ.seam_germ_meets k.1.1 k.1.2 hη0 (W := (h '' Icc c 1)ᶜ)
      (by rw [k.2]; exact hKc.isOpen_compl.mem_nhds hpK)
    obtain ⟨t', ht', ht'y⟩ := hOk ⟨t, ht, rfl⟩
    have hyp : Γ.edge k.1.1 t ≠ p := hOp k.1.1 k.1.2 t ht
    have ht'0 : t' ≠ 0 := fun h0 ↦ hyp (by rw [← ht'y, h0, hh0])
    have ht'c : t' < c := not_le.mp fun hle ↦ htW ⟨t', ⟨hle, ht'.2⟩, ht'y⟩
    have hyk₀ : Γ.edge k.1.1 t ∈ Cc k₀ :=
      hk₀ ⟨t', ⟨lt_of_le_of_ne ht'.1 (Ne.symm ht'0), ht'c.le⟩, ht'y⟩
    by_contra hkk
    exact hyp (hCcd k k₀ hkk ⟨⟨t, ht.1, rfl⟩, hyk₀⟩)
  have hall : ∀ k, k = kf ∨ k = kg := by
    intro k
    rcases hside' k with h | h
    · exact Or.inl (hnear k f a hf hf0 ha.1 ha.2 hfp kf hkf h)
    · exact Or.inr (hnear k g a' hg hg0 ha'.1 ha'.2 hgp kg hkg h)
  have hne : kf ≠ kg := by
    intro hkk
    rcases hside' kf with h | h
    · have hg1 : g a' ∈ Cc kf := by rw [hkk]; exact hkg ⟨a', ⟨ha'.1, le_rfl⟩, rfl⟩
      have hga := hgp a' ⟨ha'.1, ha'.2.le⟩
      obtain ⟨t, ht, hty⟩ := h (hCO kf _ hg1 hga)
      exact hga (hFG _ ⟨t, ht, hty⟩ ⟨a', ⟨ha'.1.le, ha'.2.le⟩, rfl⟩)
    · have hf1 : f a ∈ Cc kf := hkf ⟨a, ⟨ha.1, le_rfl⟩, rfl⟩
      have hfa := hfp a ⟨ha.1, ha.2.le⟩
      obtain ⟨t, ht, hty⟩ := h (hCO kf _ hf1 hfa)
      exact hfa (hFG _ ⟨a, ⟨ha.1.le, ha.2.le⟩, rfl⟩ ⟨t, ht, hty⟩)
  unfold valence
  rw [Nat.card_eq_two_iff]
  refine ⟨kf, kg, hne, ?_⟩
  ext k
  simp only [mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
  exact hall k

end ManifoldGraph
