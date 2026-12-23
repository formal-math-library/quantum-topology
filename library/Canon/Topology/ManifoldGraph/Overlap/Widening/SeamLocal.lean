import Canon.Topology.ManifoldGraph.Overlap


open Set Topology

namespace ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem seam_loop_notMem (Γ : ManifoldGraph I M) (k : Fin Γ.nC) (t : ℝ) :
    Γ.loop k t ∉ Γ.V ∪ I.boundary M := by
  have hper : Γ.loop k (t - ⌊t⌋ * 1) = Γ.loop k t := (Γ.periodic_loop k).sub_int_mul_eq ⌊t⌋
  rw [mul_one] at hper
  rw [← hper]
  refine Γ.cell_notMem (.inr k) (t - ⌊t⌋) (show t - ⌊t⌋ ∈ Ico (0 : ℝ) 1 from ⟨?_, ?_⟩)
  · rw [Int.self_sub_floor]
    exact Int.fract_nonneg t
  · rw [Int.self_sub_floor]
    exact Int.fract_lt_one t

theorem seam_loop_fract (Γ : ManifoldGraph I M) (k : Fin Γ.nC) (t : ℝ) :
    Γ.loop k (Int.fract t) = Γ.loop k t := by
  have hper : Γ.loop k (t - ⌊t⌋ * 1) = Γ.loop k t := (Γ.periodic_loop k).sub_int_mul_eq ⌊t⌋
  rw [mul_one] at hper
  exact hper

theorem seam_Icc_cases {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact Or.inl h0.symm
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨h0, h1⟩)

theorem seam_exists_nhds_support_subset_ends [T2Space M] (Γ : ManifoldGraph I M) {p : M}
    (hp : p ∈ Γ.V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 p, Γ.support ∩ U ⊆ insert p (⋃ (i : Fin Γ.nE) (b : Bool)
      (_ : Γ.edge i (if b then 1 else 0) = p),
      Γ.edge i '' (Icc 0 1 ∩ Ioo ((if b then 1 else 0) - δ) ((if b then 1 else 0) + δ))) := by
  classical
  set O : Fin Γ.nE → Set ℝ := fun i ↦ ⋃ (b : Bool) (_ : Γ.edge i (if b then 1 else 0) = p),
    Ioo ((if b then (1 : ℝ) else 0) - δ) ((if b then 1 else 0) + δ) with hO
  have hOopen : ∀ i, IsOpen (O i) := fun i ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo
  set K : Set M := (Γ.V \ {p}) ∪ (⋃ i, Γ.edge i '' (Icc 0 1 \ O i)) ∪
    ⋃ k, Γ.loop k '' Icc 0 1 with hK
  have hKc : IsClosed K := by
    refine ((Γ.finite_V.sdiff).isClosed.union ?_).union ?_
    · exact isClosed_iUnion_of_finite fun i ↦
        ((isCompact_Icc.diff (hOopen i)).image_of_continuousOn
          ((Γ.contMDiffOn_edge i).continuousOn.mono sdiff_subset)).isClosed
    · exact isClosed_iUnion_of_finite fun k ↦
        (isCompact_Icc.image (Γ.contMDiff_loop k).continuous).isClosed
  have hpK : p ∉ K := by
    rintro ((⟨-, h⟩ | h) | h)
    · exact h rfl
    · obtain ⟨i, t, ⟨ht, htO⟩, hpt⟩ := mem_iUnion.mp h
      rcases seam_Icc_cases ht with rfl | rfl | ht'
      · exact htO (mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨by simpa using hpt, by simp [hδ]⟩⟩)
      · exact htO (mem_iUnion.mpr ⟨true, mem_iUnion.mpr ⟨by simpa using hpt, by simp [hδ]⟩⟩)
      · exact Γ.cell_notMem (.inl i) t ht' (Or.inl (show Γ.edge i t ∈ Γ.V from hpt ▸ hp))
    · obtain ⟨k, t, -, hpt⟩ := mem_iUnion.mp h
      exact Γ.seam_loop_notMem k t (Or.inl (hpt ▸ hp))
  refine ⟨Kᶜ, hKc.isOpen_compl.mem_nhds hpK, ?_⟩
  rintro y ⟨hy, hyK⟩
  rcases hy with hy | hy
  · by_cases hyp : y = p
    · exact Or.inl hyp
    · exact (hyK (Or.inl (Or.inl ⟨hy, hyp⟩))).elim
  obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.mp hy
  rcases c with i | k
  · change t ∈ Icc (0 : ℝ) 1 at ht
    by_cases htO : t ∈ O i
    · obtain ⟨b, hb⟩ := mem_iUnion.mp htO
      obtain ⟨hbp, hbt⟩ := mem_iUnion.mp hb
      exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hbp, t, ⟨ht, hbt⟩, rfl⟩⟩⟩)
    · exact (hyK (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, t, ⟨ht, htO⟩, rfl⟩)))).elim
  · refine (hyK (Or.inr (mem_iUnion.mpr ⟨k, Int.fract t, ⟨Int.fract_nonneg t,
      (Int.fract_lt_one t).le⟩, Γ.seam_loop_fract k t⟩))).elim

theorem seam_edge_injOn (Γ : ManifoldGraph I M) (i : Fin Γ.nE) :
    InjOn (Γ.edge i) (Ioo 0 1) :=
  fun t ht t' ht' h ↦ (Γ.cell_inj (.inl i) (.inl i) t t' ht ht' h).2

theorem seam_loop_injOn (Γ : ManifoldGraph I M) (k : Fin Γ.nC) (a : ℝ) :
    InjOn (Γ.loop k) (Ioo a (a + 1)) := by
  intro t ht t' ht' h
  have h2 : Γ.loop k (Int.fract t) = Γ.loop k (Int.fract t') := by
    rw [Γ.seam_loop_fract, Γ.seam_loop_fract]
    exact h
  have h3 := (Γ.cell_inj (.inr k) (.inr k) (Int.fract t) (Int.fract t')
    (show Int.fract t ∈ Ico (0 : ℝ) 1 from ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩)
    (show Int.fract t' ∈ Ico (0 : ℝ) 1 from ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩) h2).2
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp h3
  have hz1 : (z : ℝ) < 1 := by rw [← hz]; linarith [ht.1, ht.2, ht'.1, ht'.2]
  have hz2 : (-1 : ℝ) < z := by rw [← hz]; linarith [ht.1, ht.2, ht'.1, ht'.2]
  have hz1' : z < 1 := by exact_mod_cast hz1
  have hz2' : -1 < z := by exact_mod_cast hz2
  have hz0 : z = 0 := by omega
  rw [hz0, Int.cast_zero] at hz
  linarith

theorem seam_exists_nhds_support_subset_edge [T2Space M] (Γ : ManifoldGraph I M) (i : Fin Γ.nE)
    {s δ : ℝ} (hW : Icc (s - δ) (s + δ) ⊆ Ioo 0 1) (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 (Γ.edge i s), Γ.support ∩ U ⊆ Γ.edge i '' Ioo (s - δ) (s + δ) := by
  classical
  have hs : s ∈ Ioo (0 : ℝ) 1 := hW ⟨by linarith, by linarith⟩
  set Q : Fin Γ.nE → Set ℝ := fun i' ↦
    if i' = i then Icc 0 1 \ Ioo (s - δ) (s + δ) else Icc 0 1 with hQ
  have hQc : ∀ i', IsCompact (Q i') := fun i' ↦ by
    simp only [hQ]
    split_ifs
    · exact isCompact_Icc.diff isOpen_Ioo
    · exact isCompact_Icc
  have hQs : ∀ i', Q i' ⊆ Icc 0 1 := fun i' ↦ by
    simp only [hQ]
    split_ifs
    · exact sdiff_subset
    · exact subset_rfl
  set K : Set M := Γ.V ∪ (⋃ i', Γ.edge i' '' Q i') ∪ ⋃ k, Γ.loop k '' Icc 0 1 with hK
  have hKc : IsClosed K := by
    refine (Γ.finite_V.isClosed.union ?_).union ?_
    · exact isClosed_iUnion_of_finite fun i' ↦ ((hQc i').image_of_continuousOn
          ((Γ.contMDiffOn_edge i').continuousOn.mono (hQs i'))).isClosed
    · exact isClosed_iUnion_of_finite fun k ↦
        (isCompact_Icc.image (Γ.contMDiff_loop k).continuous).isClosed
  have hpV : Γ.edge i s ∉ Γ.V := fun h ↦ Γ.cell_notMem (.inl i) s hs (Or.inl h)
  have hpK : Γ.edge i s ∉ K := by
    rintro ((h | h) | h)
    · exact hpV h
    · obtain ⟨i', t, ht, hpt⟩ := mem_iUnion.mp h
      rcases seam_Icc_cases (hQs i' ht) with rfl | rfl | ht'
      · have h0 := Γ.edge_end_mem i' false
        simp only [Bool.false_eq_true, if_false] at h0
        exact hpV (by rw [← hpt]; exact h0)
      · have h1 := Γ.edge_end_mem i' true
        simp only [if_true] at h1
        exact hpV (by rw [← hpt]; exact h1)
      · obtain ⟨h1, h2⟩ := Γ.cell_inj (.inl i') (.inl i) t s ht' hs hpt
        cases h1
        subst h2
        simp only [hQ, if_true] at ht
        exact ht.2 ⟨by linarith, by linarith⟩
    · obtain ⟨k, t, -, hpt⟩ := mem_iUnion.mp h
      have := Γ.cell_inj (.inr k) (.inl i) (Int.fract t) s
        (show Int.fract t ∈ Ico (0 : ℝ) 1 from ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩) hs
        (by change Γ.loop k (Int.fract t) = Γ.edge i s; rw [Γ.seam_loop_fract]; exact hpt)
      exact absurd this.1 (by simp)
  refine ⟨Kᶜ, hKc.isOpen_compl.mem_nhds hpK, ?_⟩
  rintro y ⟨hy, hyK⟩
  rcases hy with hy | hy
  · exact (hyK (Or.inl (Or.inl hy))).elim
  obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.mp hy
  rcases c with i' | k
  · change t ∈ Icc (0 : ℝ) 1 at ht
    by_cases hii : i' = i ∧ t ∈ Ioo (s - δ) (s + δ)
    · obtain ⟨rfl, htW⟩ := hii
      exact ⟨t, htW, rfl⟩
    · refine (hyK (Or.inl (Or.inr (mem_iUnion.mpr ⟨i', t, ?_, rfl⟩)))).elim
      simp only [hQ]
      split_ifs with h
      · exact ⟨ht, fun hW' ↦ hii ⟨h, hW'⟩⟩
      · exact ht
  · exact (hyK (Or.inr (mem_iUnion.mpr ⟨k, Int.fract t, ⟨Int.fract_nonneg t,
      (Int.fract_lt_one t).le⟩, Γ.seam_loop_fract k t⟩))).elim

theorem seam_exists_nhds_support_subset_loop [T2Space M] (Γ : ManifoldGraph I M) (k : Fin Γ.nC)
    {s δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ U ∈ 𝓝 (Γ.loop k s), Γ.support ∩ U ⊆ Γ.loop k '' Ioo (s - δ) (s + δ) := by
  classical
  set Q : Fin Γ.nC → Set ℝ := fun k' ↦
    if k' = k then Icc (s + δ) (s + 1 - δ) else Icc 0 1 with hQ
  have hQc : ∀ k', IsCompact (Q k') := fun k' ↦ by
    simp only [hQ]
    split_ifs
    · exact isCompact_Icc
    · exact isCompact_Icc
  set K : Set M := Γ.V ∪ (⋃ i, Γ.edge i '' Icc 0 1) ∪ ⋃ k', Γ.loop k' '' Q k' with hK
  have hKc : IsClosed K := by
    refine (Γ.finite_V.isClosed.union ?_).union ?_
    · exact isClosed_iUnion_of_finite fun i ↦ (isCompact_Icc.image_of_continuousOn
          (Γ.contMDiffOn_edge i).continuousOn).isClosed
    · exact isClosed_iUnion_of_finite fun k' ↦
        ((hQc k').image (Γ.contMDiff_loop k').continuous).isClosed
  have hfs : Int.fract s ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
  have hpK : Γ.loop k s ∉ K := by
    rintro ((h | h) | h)
    · exact Γ.seam_loop_notMem k s (Or.inl h)
    · obtain ⟨i, t, ht, hpt⟩ := mem_iUnion.mp h
      rcases seam_Icc_cases ht with rfl | rfl | ht'
      · have h0 := Γ.edge_end_mem i false
        simp only [Bool.false_eq_true, if_false] at h0
        exact Γ.seam_loop_notMem k s (Or.inl (by rw [← hpt]; exact h0))
      · have h1 := Γ.edge_end_mem i true
        simp only [if_true] at h1
        exact Γ.seam_loop_notMem k s (Or.inl (by rw [← hpt]; exact h1))
      · have := Γ.cell_inj (.inl i) (.inr k) t (Int.fract s) ht' hfs
          (by change Γ.edge i t = Γ.loop k (Int.fract s); rw [Γ.seam_loop_fract]; exact hpt)
        exact absurd this.1 (by simp)
    · obtain ⟨k', t, ht, hpt⟩ := mem_iUnion.mp h
      have := Γ.cell_inj (.inr k') (.inr k) (Int.fract t) (Int.fract s)
        (show Int.fract t ∈ Ico (0 : ℝ) 1 from ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩) hfs
        (by
          change Γ.loop k' (Int.fract t) = Γ.loop k (Int.fract s)
          rw [Γ.seam_loop_fract, Γ.seam_loop_fract]
          exact hpt)
      obtain ⟨h1, h2⟩ := this
      cases h1
      simp only [hQ, if_true] at ht
      obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp h2
      have hz1 : (z : ℝ) < 1 := by rw [← hz]; linarith [ht.1, ht.2]
      have hz2 : (0 : ℝ) < z := by rw [← hz]; linarith [ht.1, ht.2]
      have hz1' : z < 1 := by exact_mod_cast hz1
      have hz2' : 0 < z := by exact_mod_cast hz2
      omega
  refine ⟨Kᶜ, hKc.isOpen_compl.mem_nhds hpK, ?_⟩
  rintro y ⟨hy, hyK⟩
  rcases hy with hy | hy
  · exact (hyK (Or.inl (Or.inl hy))).elim
  obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.mp hy
  rcases c with i | k'
  · exact (hyK (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, t, ht, rfl⟩)))).elim
  · change Γ.loop k' t ∈ Γ.loop k '' Ioo (s - δ) (s + δ)
    by_cases hkk : k' = k
    · subst hkk
      set u : ℝ := t - ⌊t - (s - δ)⌋ with hu
      have hlu : Γ.loop k' u = Γ.loop k' t := by
        have := (Γ.periodic_loop k').sub_int_mul_eq (n := ⌊t - (s - δ)⌋) (x := t)
        rw [mul_one] at this
        exact this
      have hu1 : s - δ ≤ u := by
        have := Int.floor_le (t - (s - δ))
        rw [hu]
        linarith
      have hu2 : u < s - δ + 1 := by
        have := Int.lt_floor_add_one (t - (s - δ))
        rw [hu]
        linarith
      rw [← hlu]
      rcases eq_or_lt_of_le hu1 with hu3 | hu3
      · have hl1 : Γ.loop k' (u + 1) = Γ.loop k' u := (Γ.periodic_loop k') u
        refine (hyK (Or.inr (mem_iUnion.mpr ⟨k', u + 1, ?_, by rw [hl1, hlu]; rfl⟩))).elim
        simp only [hQ, if_true]
        exact ⟨by linarith, by linarith⟩
      · by_cases hu4 : u < s + δ
        · exact ⟨u, ⟨hu3, hu4⟩, rfl⟩
        · refine (hyK (Or.inr (mem_iUnion.mpr ⟨k', u, ?_, hlu⟩))).elim
          simp only [hQ, if_true]
          exact ⟨by linarith, by linarith⟩
    · refine (hyK (Or.inr (mem_iUnion.mpr ⟨k', Int.fract t, ?_,
        Γ.seam_loop_fract k' t⟩))).elim
      simp only [hQ, if_neg hkk]
      exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

end ManifoldGraph
