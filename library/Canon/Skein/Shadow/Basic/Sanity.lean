import Canon.Skein.Shadow.Basic

noncomputable section

open Set Topology Filter SimplePolyhedron
open scoped Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ShadowSanity

/-- The cone on the 1-skeleton of a tetrahedron, as a space. -/
abbrev TetCone : Type := LocalModel.vertex.carrier

theorem tetVertex_ne_zero (i : Fin 4) : tetVertex i ≠ 0 := by
  intro h
  have := congrFun h 0
  fin_cases i <;> simp [tetVertex] at this

/-- The cone on the 1-skeleton of a tetrahedron is a fake surface.
Catalogue: qt-def-fake-surface. -/
theorem isFakeSurface_tetCone : IsFakeSurface TetCone :=
  ⟨inferInstance, fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩⟩

/-- A point is not a fake surface: the cone has no isolated points.
Catalogue: qt-def-fake-surface. -/
theorem not_isFakeSurface_unit : ¬IsFakeSurface Unit := by
  rintro ⟨-, h⟩
  obtain ⟨e, he⟩ := h ()
  have hsrc : e.source = {()} := eq_singleton_iff_unique_mem.2 ⟨he, fun _ _ => rfl⟩
  have hopen : IsOpen ({e ()} : Set TetCone) := by
    rw [← image_singleton, ← hsrc, e.image_source_eq_target]; exact e.open_target
  obtain ⟨t, ht, htpre⟩ := isOpen_induced_iff.1 hopen
  have hyt : (e () : Fin 3 → ℝ) ∈ t := by
    have : e () ∈ Subtype.val ⁻¹' t := htpre ▸ mem_singleton _
    exact this
  have hy := (e ()).2
  simp only [LocalModel.carrier, mem_iUnion] at hy
  obtain ⟨i, j, hij, α, β, hα, hβ, hxy⟩ := hy
  have hc : Tendsto (fun s : ℝ => (e () : Fin 3 → ℝ) + s • tetVertex i) (𝓝 0)
      (𝓝 (e () : Fin 3 → ℝ)) := by
    have hcont : Continuous fun s : ℝ => (e () : Fin 3 → ℝ) + s • tetVertex i := by fun_prop
    simpa using hcont.tendsto 0
  obtain ⟨s, hs, hs0⟩ := (((hc.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
    (ht.mem_nhds hyt)).and self_mem_nhdsWithin).exists
  have hmem : (e () : Fin 3 → ℝ) + s • tetVertex i ∈ LocalModel.vertex.carrier := by
    simp only [LocalModel.carrier, mem_iUnion]
    exact ⟨i, j, hij, α + s, β, by linarith, hβ, by rw [hxy, add_smul]; abel⟩
  have hin : (⟨_, hmem⟩ : TetCone) ∈ Subtype.val ⁻¹' t := hs
  rw [htpre, mem_singleton_iff] at hin
  have h0 : s • tetVertex i = 0 := add_eq_left.1 (congrArg Subtype.val hin)
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact hs0.ne' h1
  · exact tetVertex_ne_zero i h1

/-- On the cone, `α + β` is at most the sup norm of `α • tetVertex i + β • tetVertex j`: two
vertices of the tetrahedron agree in one coordinate. -/
theorem add_le_norm_tetCone (i j : Fin 4) (hij : i ≠ j) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α + β ≤ ‖α • tetVertex i + β • tetVertex j‖ := by
  have key : ∃ k : Fin 3, (α • tetVertex i + β • tetVertex j) k = α + β ∨
      (α • tetVertex i + β • tetVertex j) k = -(α + β) := by
    fin_cases i <;> fin_cases j <;> simp [tetVertex, Fin.exists_fin_succ, add_comm] at hij ⊢
  obtain ⟨k, hk'⟩ := key
  have hk : |(α • tetVertex i + β • tetVertex j) k| = α + β :=
    (abs_eq (add_nonneg hα hβ)).2 hk'
  rw [← hk, ← Real.norm_eq_abs]
  exact norm_le_pi_norm _ k

/-- The base vertex `tetVertex 0` lies in the cone with its base (`α = 1`, `β = 0`). -/
theorem tetVertex_zero_mem_tetConeBase :
    tetVertex 0 ∈ ⋃ (i : Fin 4) (j : Fin 4) (_ : i ≠ j),
      {y : Fin 3 → ℝ | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
        y = α • tetVertex i + β • tetVertex j} := by
  simp only [mem_iUnion]
  exact ⟨0, 1, by decide, 1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩

/-- The cone over the 1-skeleton of a tetrahedron, with its base (`α + β ≤ 1`), is a fake surface:
its base points, such as `tetVertex 0`, are boundary points, which the open cone of
`IsFakeSurface` does not have (that `IsFakeSurface` fails here is invariance of domain, not
proved here).
Catalogue: qt-def-fake-surface. -/
theorem isFakeSurfaceWithBoundary_tetConeBase :
    IsFakeSurfaceWithBoundary ↥(⋃ (i : Fin 4) (j : Fin 4) (_ : i ≠ j),
      {y : Fin 3 → ℝ | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
        y = α • tetVertex i + β • tetVertex j}) :=
  ⟨inferInstance, fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩⟩

/-- A point is not a fake surface with boundary: the cone with its base has no isolated points.
Catalogue: qt-def-fake-surface. -/
theorem not_isFakeSurfaceWithBoundary_unit : ¬IsFakeSurfaceWithBoundary Unit := by
  rintro ⟨-, h⟩
  obtain ⟨e, he⟩ := h ()
  have hsrc : e.source = {()} := eq_singleton_iff_unique_mem.2 ⟨he, fun _ _ => rfl⟩
  have hopen : IsOpen ({e ()} : Set _) := by
    rw [← image_singleton, ← hsrc, e.image_source_eq_target]; exact e.open_target
  obtain ⟨t, ht, htpre⟩ := isOpen_induced_iff.1 hopen
  have hyt : (e () : Fin 3 → ℝ) ∈ t := by
    have : e () ∈ Subtype.val ⁻¹' t := htpre ▸ mem_singleton _
    exact this
  have hy := (e ()).2
  simp only [mem_iUnion] at hy
  obtain ⟨i, j, hij, α, β, hα, hβ, hαβ, hxy⟩ := hy
  obtain ⟨w, hw0, hwmem⟩ : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ s ∈ Ioo (0 : ℝ) 1, ∃ α' β' : ℝ,
      0 ≤ α' ∧ 0 ≤ β' ∧ α' + β' ≤ 1 ∧
        (e () : Fin 3 → ℝ) + s • w = α' • tetVertex i + β' • tetVertex j := by
    by_cases hy0 : (e () : Fin 3 → ℝ) = 0
    · refine ⟨tetVertex i, tetVertex_ne_zero i, fun s hs => ⟨s, 0, hs.1.le, le_rfl, ?_, ?_⟩⟩
      · linarith [hs.2]
      · rw [hy0]; simp
    · refine ⟨-(e () : Fin 3 → ℝ), neg_ne_zero.2 hy0, fun s hs =>
        ⟨(1 - s) * α, (1 - s) * β, ?_, ?_, ?_, ?_⟩⟩
      · nlinarith [hs.2]
      · nlinarith [hs.2]
      · nlinarith [hs.1, hs.2]
      · rw [hxy]; module
  have hc : Tendsto (fun s : ℝ => (e () : Fin 3 → ℝ) + s • w) (𝓝 0)
      (𝓝 (e () : Fin 3 → ℝ)) := by
    have hcont : Continuous fun s : ℝ => (e () : Fin 3 → ℝ) + s • w := by fun_prop
    simpa using hcont.tendsto 0
  obtain ⟨s, hs, hs01⟩ := (((hc.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
    (ht.mem_nhds hyt)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨α', β', hα', hβ', hαβ', hw⟩ := hwmem s hs01
  have hmem : (e () : Fin 3 → ℝ) + s • w ∈ ⋃ (i : Fin 4) (j : Fin 4) (_ : i ≠ j),
      {y : Fin 3 → ℝ | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
        y = α • tetVertex i + β • tetVertex j} := by
    simp only [mem_iUnion]
    exact ⟨i, j, hij, α', β', hα', hβ', hαβ', hw⟩
  have hin : (⟨_, hmem⟩ : ↥(⋃ (i : Fin 4) (j : Fin 4) (_ : i ≠ j),
      {y : Fin 3 → ℝ | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
        y = α • tetVertex i + β • tetVertex j})) ∈ Subtype.val ⁻¹' t := hs
  rw [htpre, mem_singleton_iff] at hin
  have h0 : s • w = 0 := add_eq_left.1 (congrArg Subtype.val hin)
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact hs01.1.ne' h1
  · exact hw0 h1

/-- The special case: a fake surface without boundary points (`IsFakeSurface`, charts into the open
cone) is a fake surface. A chart into the open cone, scaled into the unit ball of the sup norm,
lands in the cone with its base, where the two cones agree.
Catalogue: qt-def-fake-surface. -/
theorem isFakeSurfaceWithBoundary_of_isFakeSurface {X : Type*} [TopologicalSpace X]
    (h : IsFakeSurface X) : IsFakeSurfaceWithBoundary X := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨e, hx⟩ := h.2 x
  set C : Set (Fin 3 → ℝ) := ⋃ (i) (j) (_ : i ≠ j),
    {y : Fin 3 → ℝ | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ y = α • tetVertex i + β • tetVertex j}
    with hC
  have hCV : ∀ y ∈ C, y ∈ LocalModel.vertex.carrier := by
    intro y hy
    simp only [hC, mem_iUnion, mem_ofPred_eq] at hy
    obtain ⟨i, j, hij, α, β, hα, hβ, -, rfl⟩ := hy
    simp only [LocalModel.carrier, mem_iUnion, mem_ofPred_eq]
    exact ⟨i, j, hij, α, β, hα, hβ, rfl⟩
  have hVC : ∀ y ∈ LocalModel.vertex.carrier, ‖y‖ < 1 → y ∈ C := by
    intro y hy hy1
    simp only [LocalModel.carrier, mem_iUnion, mem_ofPred_eq] at hy
    obtain ⟨i, j, hij, α, β, hα, hβ, rfl⟩ := hy
    simp only [hC, mem_iUnion, mem_ofPred_eq]
    exact ⟨i, j, hij, α, β, hα, hβ, (add_le_norm_tetCone i j hij α β hα hβ).trans hy1.le, rfl⟩
  have hsc : ∀ c : ℝ, 0 ≤ c → ∀ y ∈ LocalModel.vertex.carrier,
      c • y ∈ LocalModel.vertex.carrier := by
    intro c hc y hy
    simp only [LocalModel.carrier, mem_iUnion, mem_ofPred_eq] at hy ⊢
    obtain ⟨i, j, hij, α, β, hα, hβ, rfl⟩ := hy
    exact ⟨i, j, hij, c * α, c * β, mul_nonneg hc hα, mul_nonneg hc hβ,
      by rw [smul_add, smul_smul, smul_smul]⟩
  set c : ℝ := (‖(e x : Fin 3 → ℝ)‖ + 1)⁻¹ with hcdef
  have hc : 0 < c := by positivity
  let S : LocalModel.vertex.carrier ≃ₜ LocalModel.vertex.carrier :=
    { toFun := fun y => ⟨c • (y : Fin 3 → ℝ), hsc c hc.le _ y.2⟩
      invFun := fun y => ⟨c⁻¹ • (y : Fin 3 → ℝ), hsc _ (inv_nonneg.2 hc.le) _ y.2⟩
      left_inv := fun y => Subtype.ext (by simp [smul_smul, hc.ne'])
      right_inv := fun y => Subtype.ext (by simp [smul_smul, hc.ne'])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h0C : (0 : Fin 3 → ℝ) ∈ C := by
    simp only [hC, mem_iUnion, mem_ofPred_eq]
    exact ⟨0, 1, by decide, 0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
  let f : {w : C // ‖(w : Fin 3 → ℝ)‖ < 1} → LocalModel.vertex.carrier :=
    fun w => ⟨w.1.1, hCV _ w.1.2⟩
  let g : {w : C // ‖(w : Fin 3 → ℝ)‖ < 1} → C := fun w => w.1
  have hrange : range f = {y : LocalModel.vertex.carrier | ‖(y : Fin 3 → ℝ)‖ < 1} := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact w.2
    · intro hy
      exact ⟨⟨⟨y.1, hVC _ y.2 hy⟩, hy⟩, rfl⟩
  have hf : IsOpenEmbedding f := by
    refine ⟨?_, ?_⟩
    · have h2 : IsEmbedding fun w : {w : C // ‖(w : Fin 3 → ℝ)‖ < 1} => (w.1.1 : Fin 3 → ℝ) :=
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      rw [← IsEmbedding.of_comp_iff IsEmbedding.subtypeVal]
      exact h2
    · rw [hrange]
      exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hg : IsOpenEmbedding g :=
    (isOpen_lt (continuous_norm.comp continuous_subtype_val)
      continuous_const).isOpenEmbedding_subtypeVal
  have : Nonempty {w : C // ‖(w : Fin 3 → ℝ)‖ < 1} := ⟨⟨⟨0, h0C⟩, by simp⟩⟩
  refine ⟨(e.transHomeomorph S).trans ((hf.toOpenPartialHomeomorph f).symm.trans
    (hg.toOpenPartialHomeomorph g)), ?_⟩
  have hlt : ‖c • (e x : Fin 3 → ℝ)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hcdef, inv_mul_lt_iff₀ (by positivity)]
    linarith
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.transHomeomorph_source,
    OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, hrange,
    mem_inter_iff, mem_preimage, mem_ofPred_eq]
  exact ⟨hx, hlt⟩

/-- The empty shadow of the empty 3-manifold, in the empty 4-manifold. -/
def emptyShadow : LinkShadow Empty (∅ : Set Empty) where
  W := Empty
  charted := ChartedSpace.empty _ _
  boundaryEquiv := Homeomorph.empty
  P := ∅
  isSimplePolyhedron :=
    ⟨inferInstance, isCompact_iff_compactSpace.1 isCompact_empty, fun x => x.1.elim⟩
  isSpine := ⟨Homeomorph.empty, fun x => x.1.elim⟩
  inter_boundary := by ext x; exact x.elim
  mem_boundary_iff := fun x => x.1.elim
  boundaryEdge_eq_empty := by ext x; exact x.1.elim

/-- The empty shadow is locally flat: its spine is empty.
Catalogue: qt-def-shadow-number. -/
theorem emptyShadow_isLocallyFlat : emptyShadow.IsLocallyFlat :=
  fun x _ => (x : Empty).elim

/-- The empty 3-manifold has shadow number `0`.
Catalogue: qt-def-shadow-number. -/
theorem shadowNumber_empty : shadowNumber Empty = 0 :=
  le_antisymm ((iInf_le _ ⟨emptyShadow, emptyShadow_isLocallyFlat⟩).trans_eq
    (Set.encard_eq_zero.2 (by ext x; exact (x.1 : Empty).elim))) (by simp)

/-- A space that is not Hausdorff bounds no 4-manifold, so has shadow number `⊤`.
Catalogue: qt-def-shadow-number. -/
theorem shadowNumber_eq_top_of_not_t2Space (N : Type) [TopologicalSpace N] (h : ¬T2Space N) :
    shadowNumber N = ⊤ := by
  have : IsEmpty {S : LinkShadow N (∅ : Set N) // S.IsLocallyFlat} :=
    ⟨fun S => h S.1.boundaryEquiv.symm.t2Space⟩
  exact iInf_of_empty _

/-- The two-point indiscrete space. -/
def IndiscretePair : Type := Bool

instance : TopologicalSpace IndiscretePair := ⊤

/-- The two-point indiscrete space has no shadow: its shadow number is `⊤`.
Catalogue: qt-def-shadow-number. -/
theorem shadowNumber_indiscretePair : shadowNumber IndiscretePair = ⊤ := by
  refine shadowNumber_eq_top_of_not_t2Space _ fun h => ?_
  obtain ⟨U, V, hU, hV, hu, hv, hUV⟩ :=
    t2_separation (X := IndiscretePair) (x := true) (y := false) fun h => Bool.noConfusion h
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl
  · exact hu
  rcases (TopologicalSpace.isOpen_top_iff V).1 hV with rfl | rfl
  · exact hv
  exact hUV.ne_of_mem (mem_univ true) (mem_univ true) rfl

/-- Test (not proved): the 3-sphere has shadow number `0` (it is a graph manifold; a shadow is
`S²` in `CP² ∖ B⁴`). Stated as a `Prop`.
Catalogue: qt-def-shadow-number. -/
def ShadowNumberSphereTest : Prop :=
  shadowNumber (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 0

/-- `K_{n+1}` is a connected sum: some knot ambient isotopic to it meets the plane `x₀ = 0` in
exactly two points and agrees with a `K_n` on `x₀ ≤ 0` and with a copy of `K` on `x₀ ≥ 0`.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem IsConnectedSumPow.exists_of_succ {K k : ParametrizedKnot} {n : ℕ}
    (h : K.IsConnectedSumPow (n + 1) k) :
    ∃ k₁ k₂ k' : ParametrizedKnot, K.IsConnectedSumPow n k₁ ∧ k₂.AmbientIsotopic K ∧
      k'.AmbientIsotopic k ∧ {z | k' z 0 = 0}.ncard = 2 ∧ (∀ z, k' z 0 ≤ 0 → k₁ z = k' z) ∧
      ∀ z, 0 ≤ k' z 0 → k₂ z = k' z := by
  obtain ⟨k₁, k₂, k', h₁, h₂, h', hc⟩ := h
  exact ⟨k₁, k₂, k', h₁, h₂, h', hc.1, hc.2.2.1, hc.2.2.2.2.1⟩

/-- Test (not proved): `K_1 = K`, i.e. `unknot # K ≅ K`. Stated as a `Prop`.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
def ConnectedSumPowOneTest : Prop :=
  ∀ K k : ParametrizedKnot, K.IsConnectedSumPow 1 k ↔ k.AmbientIsotopic K

/-- `K_{n,0}` is the empty graph.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem isKnotGraph_zero_iff (K : ParametrizedKnot) (n : ℕ) (Γ : Set ℝ³) :
    IsKnotGraph K n 0 Γ ↔ Γ = ∅ := by
  constructor
  · rintro ⟨k, p, q, -, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun _ => K, fun _ => 0, fun _ => 0, by simp, by simp, by simp⟩

/-- `K_{n,1}` is a single knot `K_n`, with no tunnel.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem IsKnotGraph.exists_eq_range_of_one {K : ParametrizedKnot} {n : ℕ} {Γ : Set ℝ³}
    (h : IsKnotGraph K n 1 Γ) :
    ∃ k : ParametrizedKnot, ParametrizedKnot.IsConnectedSumPow K n k ∧ Γ = range k := by
  obtain ⟨k, p, q, hk, -, rfl⟩ := h
  refine ⟨k 0, (hk 0 one_pos).1, ?_⟩
  ext x
  simp

/-- `K_{0,1}` is an unknot (the connected sum of no copies of `K`).
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem IsKnotGraph.exists_unknot_of_zero_one {K : ParametrizedKnot} {Γ : Set ℝ³}
    (h : IsKnotGraph K 0 1 Γ) : ∃ k : ParametrizedKnot, k.IsUnknot ∧ Γ = range k :=
  IsKnotGraph.exists_eq_range_of_one h

/-- `K_{n,2}` is two copies of `K_n` joined by one straight tunnel `[p, q]` whose interior
misses both copies (a trivial tunnel).
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem IsKnotGraph.exists_of_two {K : ParametrizedKnot} {n : ℕ} {Γ : Set ℝ³}
    (h : IsKnotGraph K n 2 Γ) :
    ∃ (k₀ k₁ : ParametrizedKnot) (p q : ℝ³), K.IsConnectedSumPow n k₀ ∧
      K.IsConnectedSumPow n k₁ ∧ p ∈ range k₀ ∧ q ∈ range k₁ ∧
      Γ = range k₀ ∪ range k₁ ∪ segment ℝ p q ∧
      Disjoint (openSegment ℝ p q) (range k₀ ∪ range k₁) := by
  obtain ⟨k, p, q, hk, ht, rfl⟩ := h
  obtain ⟨hp, hpmax, hq, hqmin⟩ := ht 0 one_lt_two
  refine ⟨k 0, k 1, p 0, q 0, (hk 0 two_pos).1, (hk 1 one_lt_two).1, hp, hq, ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro (⟨i, hi, hx⟩ | ⟨i, hi, hx⟩)
      · interval_cases i
        exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx)]
      · obtain rfl : i = 0 := by omega
        exact Or.inr hx
    · rintro ((hx | hx) | hx)
      · exact Or.inl ⟨0, two_pos, hx⟩
      · exact Or.inl ⟨1, one_lt_two, hx⟩
      · exact Or.inr ⟨0, one_lt_two, hx⟩
  · obtain ⟨z₀, hz₀⟩ := hp
    obtain ⟨z₁, hz₁⟩ := hq
    have hp0 : p 0 0 < 1 := by
      have := ((hk 0 two_pos).2 z₀).2
      rw [hz₀] at this
      simpa using this
    have hq0 : 2 < q 0 0 := by
      have := ((hk 1 one_lt_two).2 z₁).1
      rw [hz₁] at this
      simpa using this
    rw [Set.disjoint_left]
    rintro x ⟨a, b, ha, hb, hab, rfl⟩ hx
    have hx0 : (a • p 0 + b • q 0) 0 = a * p 0 0 + b * q 0 0 := by simp
    rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
    · have := hpmax z
      rw [hz, hx0] at this
      nlinarith [mul_pos hb (show 0 < q 0 0 - p 0 0 by linarith)]
    · have := hqmin z
      rw [hz, hx0] at this
      nlinarith [mul_pos ha (show 0 < q 0 0 - p 0 0 by linarith)]

/-- Every positive radius is a tubular radius of the empty graph `K_{n,0}`.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem isTubularRadius_empty {ε : ℝ} (hε : 0 < ε) : IsTubularRadius ε (∅ : Set ℝ³) :=
  ⟨hε, fun δ _ => ⟨⟨Homeomorph.setCongr (by simp)⟩, ⟨Homeomorph.setCongr (by simp)⟩⟩⟩

/-- No radius `ε ≤ 0` is a tubular radius of any spatial graph: a tubular radius is positive.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem not_isTubularRadius_of_nonpos :
    ∀ (Γ : Set ℝ³) (ε : ℝ), ε ≤ 0 → ¬IsTubularRadius ε Γ :=
  fun _ _ hε h => absurd h.1 (not_lt.2 hε)

/-- The radius `1` is not a tubular radius of `Γ = ℝ³`, although every exterior there is the point
`∞`: the interior of the exterior is empty, while `S³ ∖ ℝ³ = {∞}` is not.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem not_isTubularRadius_univ : ¬IsTubularRadius 1 (univ : Set ℝ³) := by
  rintro ⟨-, h⟩
  obtain ⟨-, ⟨e⟩⟩ := h 1 ⟨one_pos, le_rfl⟩
  have hinf : (OnePoint.infty : OnePoint ℝ³) ∈ ((↑) '' (univ : Set ℝ³) : Set (OnePoint ℝ³))ᶜ := by
    simp
  obtain ⟨y, hy⟩ := e.symm ⟨_, hinf⟩
  have hext : ((↑) '' Metric.thickening 1 (univ : Set ℝ³) : Set (OnePoint ℝ³))ᶜ =
      {OnePoint.infty} := by
    rw [(univ_subset_iff.1 (Metric.self_subset_thickening one_pos univ)), image_univ,
      ← OnePoint.compl_infty, compl_compl]
  have hint : interior ({OnePoint.infty} : Set (OnePoint ℝ³)) = ∅ :=
    interior_eq_empty_iff_dense_compl.2 (OnePoint.compl_infty ▸ OnePoint.denseRange_coe)
  rw [hext, hint] at hy
  exact hy

/-- The exterior of the empty graph is all of `S³`.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem spatialGraphExterior_empty (ε : ℝ) (hε : IsTubularRadius ε ∅) :
    spatialGraphExterior ε ∅ hε = univ := by
  simp [spatialGraphExterior]

/-- The point at infinity of `S³` lies in every exterior `M_{n,g}`.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem infty_mem_spatialGraphExterior (ε : ℝ) (Γ : Set ℝ³) (hε : IsTubularRadius ε Γ) :
    (OnePoint.infty : OnePoint ℝ³) ∈ spatialGraphExterior ε Γ hε := by
  simp [spatialGraphExterior]

/-- The exterior `M_{n,g}` is compact (closed in `S³`).
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem isCompact_spatialGraphExterior (ε : ℝ) (Γ : Set ℝ³) (hε : IsTubularRadius ε Γ) :
    IsCompact (spatialGraphExterior ε Γ hε) :=
  (OnePoint.isOpen_image_coe.2 Metric.isOpen_thickening).isClosed_compl.isCompact

/-- At a tubular radius the exterior misses the graph: it lies in the open complement.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem spatialGraphExterior_subset_complement {ε : ℝ} (Γ : Set ℝ³) (hε : IsTubularRadius ε Γ) :
    spatialGraphExterior ε Γ hε ⊆ spatialGraphComplement Γ :=
  compl_subset_compl.2 (image_mono (Metric.self_subset_thickening hε.1 Γ))

/-- The point at infinity of `S³` lies in the complement of every graph.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
theorem infty_mem_spatialGraphComplement (Γ : Set ℝ³) :
    (OnePoint.infty : OnePoint ℝ³) ∈ spatialGraphComplement Γ := by
  simp [spatialGraphComplement]

end ShadowSanity
