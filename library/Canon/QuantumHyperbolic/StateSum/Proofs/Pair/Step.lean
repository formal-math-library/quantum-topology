/-
One more chart of compatibility, keeping a set along which both complexes are cut.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Step
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Displace

/-!
# One step of Whitehead's method keeping a set

Two complexes of class `C¹` covering a compact space, both cut along a set which misses the chart
or is a linear subspace in it, become compatible over a further part of the chart by isotopies
supported there that keep the set, and stay cut along it.

## Main results

* `SpineCalculus.exists_compatible_step_keeping`
-/

open Set Filter Geometry Metric Function
open scoped Topology NNReal

namespace SpineCalculus

open Canon

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
  [T2Space M] [CompactSpace M]
  {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E}
  {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M} {X : Set M}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ F]

/-- The second complex is made affine near a compact part of a chart and the first one moved along
where the two are compatible, by isotopies keeping the set along which both are cut. -/
theorem exists_affine_in_chart_keeping (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfg : f '' K.space ⊆ g '' L.space)
    {U : Set M} (hU : IsOpen U) (hτ : IsCompatibleOn K f L g U) {C₀ : Set M}
    (hC₀ : IsCompact C₀) (hC₀U : C₀ ⊆ U) {φ : OpenPartialHomeomorph M F} (hφ : φ ∈ 𝔄)
    {O : Set M} (hO : IsOpen O) (hOφ : O ⊆ φ.source) (hOf : O ⊆ f '' K.space) {C : Set M}
    (hC : IsCompact C) (hCO : C ⊆ O) (hcf : IsCutAlong K f X) (hcg : IsCutAlong L g X)
    (hXφ : Disjoint φ.source X ∨ ∃ Λ : Submodule ℝ F, ∀ p ∈ φ.source, p ∈ X ↔ φ p ∈ Λ) :
    ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂) (Φ Γ : M ≃ₜ M)
      (su : E₂ → F) (U₁ V : Set M),
      IsCutAlong K₁ (Φ ∘ f) X ∧ IsCutAlong L₁ (Γ ∘ g) X ∧
        (∀ p, Φ p ∈ X ↔ p ∈ X) ∧ (∀ p, Γ p ∈ X ↔ p ∈ X) ∧
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        K₁.space = K.space ∧ L₁.space = L.space ∧
        IsIsotopicToIdRel Oᶜ Φ ∧ IsIsotopicToIdRel Oᶜ Γ ∧
        IsOpen U₁ ∧ C₀ ⊆ U₁ ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U₁ ∧
        (∀ p ∉ O, Φ p = p) ∧ (∀ p ∉ O, Γ p = p) ∧
        IsOpen V ∧ C ⊆ V ∧ V ⊆ φ.source ∧ V ⊆ O ∧ IsPiecewiseAffineOn su L₁.space ∧
        ∀ y ∈ L₁.space, Γ (g y) ∈ V → φ (Γ (g y)) = su y := by
  classical
  have hgmem : ∀ x ∈ K.space, invFunOn g L.space (f x) ∈ L.space ∧
      g (invFunOn g L.space (f x)) = f x := fun x hx =>
    ⟨invFunOn_mem (hfg (mem_image_of_mem f hx)), invFunOn_eq (hfg (mem_image_of_mem f hx))⟩
  have hCφ : C ⊆ φ.source := hCO.trans hOφ
  -- the cut-off functions
  obtain ⟨α, hα, hαc, hαO, hα1, -⟩ := exists_c1Cutoff
    (hC.image_of_continuousOn (φ.continuousOn.mono hCφ))
    (φ.isOpen_image_of_subset_source hO hOφ) (image_mono hCO)
  have hαt : tsupport α ⊆ φ.target := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hαO hq
    exact φ.map_source (hOφ hp)
  have hαO' : φ.symm '' tsupport α ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hαO hq
    rwa [φ.left_inv (hOφ hp)]
  obtain ⟨V₀, hV₀, hCV₀, hV₀1⟩ := eventually_nhdsSet_iff_exists.1 hα1
  obtain ⟨R, hR, hCR, hRU⟩ := exists_compact_between hC₀ hU hC₀U
  have hαs : IsClosed (φ.symm '' tsupport α) :=
    (hαc.image_of_continuousOn (φ.continuousOn_symm.mono hαt)).isClosed
  have hPU : R ∩ φ.symm '' tsupport α ⊆ O ∩ U := fun p hp => ⟨hαO' hp.2, hRU hp.1⟩
  obtain ⟨γ, hγ, hγc, hγU, hγ1, hγb⟩ := exists_c1Cutoff
    ((hR.inter_right hαs).image_of_continuousOn
      (φ.continuousOn.mono fun p hp => hOφ (hPU hp).1))
    (φ.isOpen_image_of_subset_source (hO.inter hU) fun p hp => hOφ hp.1) (image_mono hPU)
  have hγt : tsupport γ ⊆ φ.target := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hγU hq
    exact φ.map_source (hOφ hp.1)
  have hγO : φ.symm '' tsupport γ ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hγU hq
    rw [φ.left_inv (hOφ hp.1)]
    exact hp.1
  obtain ⟨Lγ, hLγ⟩ := hγ.lipschitzWith_of_hasCompactSupport hγc one_ne_zero
  -- the radii
  obtain ⟨δ₁, hδ₁, hclose₁⟩ :=
    exists_radius_subset_image φ hαc hαt hC₀ isOpen_interior hCR
  obtain ⟨δ₂, hδ₂, hclose₂⟩ := exists_radius_subset_image φ hαc hαt hC
    (φ.continuousOn.isOpen_inter_preimage φ.open_source hV₀)
    fun p hp => ⟨hCφ hp, hCV₀ ⟨p, hp, rfl⟩⟩
  obtain ⟨δ, hδ0, hδ₁', hδ₂', hδγ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ) ≤ δ₁ ∧ (δ : ℝ) ≤ δ₂ ∧
      (Lγ + 1) * δ < 1 := by
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ 1 / (2 * ((Lγ : ℝ) + 1)) :=
      ⟨min δ₁ (min δ₂ (1 / (2 * ((Lγ : ℝ) + 1)))),
        lt_min hδ₁ (lt_min hδ₂ (by positivity)), min_le_left _ _,
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    refine ⟨⟨δ, hδ0.le⟩, hδ0, hδ.1, hδ.2.1, ?_⟩
    rw [← NNReal.coe_lt_coe]
    push_cast
    change ((Lγ : ℝ) + 1) * δ < 1
    have := (le_div_iff₀ (by positivity)).1 hδ.2.2
    nlinarith
  have hδ1 : δ < 1 := by
    refine lt_of_le_of_lt ?_ hδγ
    exact le_mul_of_one_le_left δ.2 le_add_self
  obtain ⟨N, e, he⟩ := exists_isVertexNumbering hg.finite
  obtain ⟨n, ⟨hLip, hbd⟩, hmem⟩ :=
    ((hg.eventually_lipschitzWith_displacement hφ he hα hαc hαt
      (hαO'.trans (interior_maximal (hOf.trans hfg) hO)) hδ0).and
      (eventually_displacement_mem (φ := φ) hg he hcg hαc hαt
        (hαO'.trans (hOf.trans hfg)))).exists
  set su := secantMap L e n fun y => φ (g y)
  set Dg : F → F := fun q => α q • (su (invFunOn g L.space (φ.symm q)) - q)
  have hDg0 : ∀ q ∉ tsupport α, Dg q = 0 := fun q hq => by
    simp [Dg, image_eq_zero_of_notMem_tsupport hq]
  obtain ⟨Γ, hΓfix, hΓ, hΓh, hΓX⟩ := exists_homeomorph_isotopic_displacement φ hαc hαt hLip hδ1
    hDg0 (X := X) (hXφ.imp_right fun ⟨Λ, hΛ⟩ => ⟨Λ, hΛ, hmem Λ hΛ⟩)
  have hDf0 : ∀ q ∉ tsupport γ, γ q • Dg q = 0 := fun q hq => by
    rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]
  have hDfLip := lipschitzWith_smul_of_bound hLip hbd hLγ hγb
  obtain ⟨Φ, hΦfix, hΦ, hΦh, hΦX⟩ :=
    exists_homeomorph_isotopic_displacement φ hγc hγt hDfLip hδγ hDf0 (X := X)
      (hXφ.imp_right fun ⟨Λ, hΛ⟩ =>
        ⟨Λ, hΛ, fun q hq hqΛ => Λ.smul_mem _ (hmem Λ hΛ q hq hqΛ)⟩)
  have hsu : IsPiecewiseAffineOn su L.space := isPiecewiseAffineOn_secantMap he hg.finite _
  -- the second complex
  obtain ⟨L₁, hL₁, hLsub, hLaff⟩ := exists_isSubdivision_eqOn_vertexMap hg.finite hsu
  have hg₀ := hg.of_isSubdivision hL₁ hLsub
  have hg₁ : IsC1Complex 𝔄 L₁ (Γ ∘ g) := by
    refine hg₀.displace hat hφ hαc hαt hLip hδ1 hDg0 hΓfix hΓ fun s hs x hx hxs _ => ?_
    have hsL : convexHull ℝ (s : Set E₂) ⊆ L.space :=
      hLsub.space_eq ▸ L₁.convexHull_subset_space hs
    obtain ⟨a, ha⟩ := exists_affine_interpolation (L₁.indep hs) su
    obtain ⟨A, hA, -⟩ := hg₀.strict φ hφ s hs x hx hxs
    have hα' := hA.comp_strict hx ((hα.contDiffAt).hasStrictFDerivAt one_ne_zero)
    obtain ⟨B, hB⟩ := hα'.smul ((StrictWithin.of_affine a _ x).sub hA) hx
    refine ⟨B, hB.congr_of_eqOn (inter_mem self_mem_nhdsWithin
      (((hg₀.continuousOn.mono (L₁.convexHull_subset_space hs)) x hx).preimage_mem_nhdsWithin
        (φ.open_source.mem_nhds hxs))) fun y hy => ?_⟩
    have hya : su y = a y := by
      rw [← hLaff (hsL hy.1), vertexMap_eq_affine hs hy.1 ha]
    simp only [Dg, φ.left_inv hy.2, hg.injOn.leftInvOn_invFunOn (hsL hy.1), hya]
  -- the first complex
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 hf.continuousOn U hU
  have hZ : IsCompact (K.space ∩ f ⁻¹' (φ.symm '' tsupport γ)) :=
    hf.isCompact_space.of_isClosed_subset
      (hf.continuousOn.preimage_isClosed_of_isClosed hf.isCompact_space.isClosed
        (hγc.image_of_continuousOn (φ.continuousOn_symm.mono hγt)).isClosed) inter_subset_left
  have hZW : K.space ∩ f ⁻¹' (φ.symm '' tsupport γ) ⊆ W := by
    rintro x ⟨hx, q, hq, hqx⟩
    obtain ⟨p, hp, hpq⟩ := hγU hq
    rw [← hpq, φ.left_inv (hOφ hp.1)] at hqx
    exact (hWeq.subset ⟨show f x ∈ U from hqx ▸ hp.2, hx⟩).1
  have hF : IsPiecewiseAffineOn (fun x => su (invFunOn g L.space (f x))) (K.space ∩ W) := by
    refine hsu.comp (hτ.mono fun x hx => ⟨hx.1, (hWeq.superset ⟨hx.2, hx.1⟩).1⟩) ?_
    exact fun x hx => (hgmem x hx.1).1
  obtain ⟨K₁, hK₁, hKsub, hKaff⟩ := exists_subdivision_affine_near hf.finite hW hF hZ hZW
  have hf₀ := hf.of_isSubdivision hK₁ hKsub
  have hf₁ : IsC1Complex 𝔄 K₁ (Φ ∘ f) := by
    refine hf₀.displace hat hφ hγc hγt hDfLip hδγ hDf0 hΦfix hΦ fun s hs x hx hxs hxA => ?_
    have hsK : convexHull ℝ (s : Set E) ⊆ K.space :=
      hKsub.space_eq ▸ K₁.convexHull_subset_space hs
    obtain ⟨a, ha, -⟩ := hKaff s hs
      ⟨x, hx, hsK hx, ⟨φ (f x), hxA, φ.left_inv hxs⟩⟩
    obtain ⟨A, hA, -⟩ := hf₀.strict φ hφ s hs x hx hxs
    have hα' := hA.comp_strict hx ((hα.contDiffAt).hasStrictFDerivAt one_ne_zero)
    have hγ' := hA.comp_strict hx ((hγ.contDiffAt).hasStrictFDerivAt one_ne_zero)
    obtain ⟨B, hB⟩ := hα'.smul ((StrictWithin.of_affine a _ x).sub hA) hx
    obtain ⟨B', hB'⟩ := hγ'.smul hB hx
    refine ⟨B', hB'.congr_of_eqOn (inter_mem self_mem_nhdsWithin
      (((hf₀.continuousOn.mono (K₁.convexHull_subset_space hs)) x hx).preimage_mem_nhdsWithin
        (φ.open_source.mem_nhds hxs))) fun y hy => ?_⟩
    have hya : su (invFunOn g L.space (f y)) = a y := ha hy.1
    simp only [Dg, φ.left_inv hy.2, hya]
  -- where the two displacements agree
  have hagree : ∀ p ∈ R, Φ p = Γ p := by
    intro p hp
    by_cases hps : p ∈ φ.source
    · refine φ.injOn (hΦ p hps).1 (hΓ p hps).1 ?_
      rw [(hΦ p hps).2, (hΓ p hps).2]
      by_cases hpA : φ p ∈ tsupport α
      · rw [hγ1.self_of_nhdsSet _ ⟨p, ⟨hp, φ p, hpA, φ.left_inv hps⟩, rfl⟩, one_smul]
      · rw [hDg0 _ hpA, smul_zero]
    · rw [hΦfix p fun ⟨a, ha, hap⟩ => hps (hap ▸ φ.map_target (hγt ha)),
        hΓfix p fun ⟨a, ha, hap⟩ => hps (hap ▸ φ.map_target (hαt ha))]
  have hΓO : ∀ p ∉ O, Γ p = p := fun p hp => hΓfix p fun h => hp (hαO' h)
  refine ⟨K₁, L₁, Φ, Γ, su, Γ '' interior R, Γ '' (φ.source ∩ φ ⁻¹' V₀) ∩ O,
    (hcf.of_exists_face hKsub.exists_face).comp (fun p hp => (hΦX p).2 hp) fun p => (hΦX p).1,
    (hcg.of_exists_face hLsub.exists_face).comp (fun p hp => (hΓX p).2 hp) fun p => (hΓX p).1,
    hΦX, hΓX, hf₁, hg₁,
    hKsub.space_eq, hLsub.space_eq, hΦh.mono (compl_subset_compl.2 hγO),
    hΓh.mono (compl_subset_compl.2 hαO'), Γ.isOpenMap _ isOpen_interior, ?_, ?_,
    fun p hp => hΦfix p fun h => hp (hγO h), hΓO,
    (Γ.isOpenMap _ (φ.continuousOn.isOpen_inter_preimage φ.open_source hV₀)).inter hO, ?_, ?_,
    inter_subset_right, hLsub.space_eq ▸ hsu, ?_⟩
  · refine hclose₁ Γ hΓfix fun p hp => ⟨(hΓ p hp).1, ?_⟩
    rw [(hΓ p hp).2, add_sub_cancel_left]
    exact (hbd _).trans hδ₁'
  · -- the change is unchanged there
    have key : ∀ z ∈ K₁.space ∩ (Φ ∘ f) ⁻¹' (Γ '' interior R),
        f z ∈ U ∧ invFunOn (Γ ∘ g) L₁.space (Φ (f z)) = invFunOn g L.space (f z) := by
      rintro z ⟨hz, p, hp, hpz⟩
      have hpz' : Φ (f z) = Γ p := hpz.symm
      have hfz : f z = p :=
        Φ.injective (hpz'.trans (hagree p (interior_subset hp)).symm)
      refine ⟨hfz ▸ hRU (interior_subset hp), ?_⟩
      have hzK : z ∈ K.space := hKsub.space_eq ▸ hz
      have hmem : invFunOn g L.space (f z) ∈ L₁.space := hLsub.space_eq ▸ (hgmem z hzK).1
      have heq : (Γ ∘ g) (invFunOn g L.space (f z)) = Φ (f z) := by
        rw [Function.comp_apply, (hgmem z hzK).2, hpz', hfz]
      rw [← heq]
      exact hg₁.injOn.leftInvOn_invFunOn hmem
    exact (hτ.mono fun z hz => ⟨hKsub.space_eq ▸ hz.1, (key z hz).1⟩).congr
      fun z hz => (key z hz).2
  · refine subset_inter (hclose₂ Γ hΓfix fun p hp => ⟨(hΓ p hp).1, ?_⟩) hCO
    rw [(hΓ p hp).2, add_sub_cancel_left]
    exact (hbd _).trans hδ₂'
  · rintro _ ⟨⟨p, hp, rfl⟩, -⟩
    exact (hΓ p hp.1).1
  · rintro y hy ⟨⟨p, ⟨hps, hpV⟩, hpy⟩, -⟩
    obtain rfl := Γ.injective hpy
    rw [(hΓ _ hps).2]
    simp only [Dg, φ.left_inv hps, hg.injOn.leftInvOn_invFunOn (hLsub.space_eq ▸ hy),
      hV₀1 _ hpV, one_smul, add_sub_cancel]

/-- By an isotopy keeping the set along which it is cut, the first complex is made affine in a
chart where the second one is, and is not moved where the two are compatible already. -/
theorem exists_compatible_of_affine_keeping (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfg : f '' K.space ⊆ g '' L.space)
    {U : Set M} (hU : IsOpen U) (hτ : IsCompatibleOn K f L g U)
    {C₀ : Set M} (hC₀ : IsCompact C₀) (hC₀U : C₀ ⊆ U) {φ : OpenPartialHomeomorph M F}
    (hφ : φ ∈ 𝔄) {C V : Set M} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V)
    (hVφ : V ⊆ φ.source) (hVf : V ⊆ f '' K.space) {su : E₂ → F}
    (hsu : IsPiecewiseAffineOn su L.space)
    (hVsu : ∀ y ∈ L.space, g y ∈ V → φ (g y) = su y) (hcf : IsCutAlong K f X)
    (hXφ : Disjoint φ.source X ∨ ∃ Λ : Submodule ℝ F, ∀ p ∈ φ.source, p ∈ X ↔ φ p ∈ Λ) :
    ∃ (K₁ : SimplicialComplex ℝ E) (Φ : M ≃ₜ M) (U₁ : Set M),
      IsCutAlong K₁ (Φ ∘ f) X ∧ (∀ p, Φ p ∈ X ↔ p ∈ X) ∧
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ K₁.space = K.space ∧
        IsIsotopicToIdRel Vᶜ Φ ∧ (∀ p ∉ V, Φ p = p) ∧
        IsOpen U₁ ∧ C₀ ⊆ U₁ ∧ C ⊆ U₁ ∧ IsCompatibleOn K₁ (Φ ∘ f) L g U₁ := by
  classical
  have hgmem : ∀ p ∈ f '' K.space,
      invFunOn g L.space p ∈ L.space ∧ g (invFunOn g L.space p) = p := fun p hp =>
    ⟨invFunOn_mem (hfg hp), invFunOn_eq (hfg hp)⟩
  obtain ⟨R, hR, hCR, hRU⟩ := exists_compact_between hC₀ hU hC₀U
  obtain ⟨Cb, hCb, hCCb, hCbV⟩ := exists_compact_between hC hV hCV
  obtain ⟨β, hβ, hβc, hβV, hβ1, -⟩ := exists_c1Cutoff
    (hC.image_of_continuousOn (φ.continuousOn.mono (hCV.trans hVφ)))
    (φ.isOpen_image_of_subset_source hV hVφ) (image_mono hCV)
  obtain ⟨V₂, hV₂, hCV₂, hV₂1⟩ := eventually_nhdsSet_iff_exists.1 hβ1
  have hβt : tsupport β ⊆ φ.target := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hβV hq
    exact φ.map_source (hVφ hp)
  have hβs : IsClosed (φ.symm '' tsupport β) :=
    (hβc.image_of_continuousOn (φ.continuousOn_symm.mono hβt)).isClosed
  have hβV' : φ.symm '' tsupport β ⊆ V := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hβV hq
    rwa [φ.left_inv (hVφ hp)]
  -- a subdivision on which the first map is affine in the chart where it must not move
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 hf.continuousOn (U ∩ V) (hU.inter hV)
  have hZ : IsCompact (K.space ∩ f ⁻¹' (R ∩ φ.symm '' tsupport β)) :=
    hf.isCompact_space.of_isClosed_subset
      (hf.continuousOn.preimage_isClosed_of_isClosed hf.isCompact_space.isClosed
        (hR.isClosed.inter hβs)) inter_subset_left
  have hZW : K.space ∩ f ⁻¹' (R ∩ φ.symm '' tsupport β) ⊆ W := fun x hx =>
    (hWeq.subset ⟨⟨hRU hx.2.1, hβV' hx.2.2⟩, hx.1⟩).1
  have hFeq : ∀ x ∈ K.space ∩ W, φ (f x) = su (invFunOn g L.space (f x)) := fun x hx => by
    have h : f x ∈ U ∩ V := (hWeq.superset ⟨hx.2, hx.1⟩).1
    obtain ⟨hmem, hval⟩ := hgmem (f x) (mem_image_of_mem f hx.1)
    rw [← hVsu _ hmem (by rw [hval]; exact h.2), hval]
  have hF : IsPiecewiseAffineOn (fun x => φ (f x)) (K.space ∩ W) := by
    refine IsPiecewiseAffineOn.congr ?_ hFeq
    exact hsu.comp (hτ.mono fun x hx => ⟨hx.1, (hWeq.superset ⟨hx.2, hx.1⟩).1.1⟩)
      fun x hx => (hgmem (f x) (mem_image_of_mem f hx.1)).1
  obtain ⟨K₂, hK₂, hK₂sub, hK₂aff⟩ := exists_subdivision_affine_near hf.finite hW hF hZ hZW
  have hf₂ := hf.of_isSubdivision hK₂ hK₂sub
  obtain ⟨δ₁, hδ₁, hclose₁⟩ := exists_radius_subset_image φ hβc hβt hC
    ((φ.continuousOn.isOpen_inter_preimage φ.open_source hV₂))
    fun p hp => ⟨hVφ (hCV hp), hCV₂ ⟨p, hp, rfl⟩⟩
  obtain ⟨δ, hδ0, hδ₁', hδ1⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ) ≤ δ₁ ∧ δ < 1 :=
    ⟨min ⟨δ₁, hδ₁.le⟩ (1 / 2), lt_min hδ₁ (by norm_num),
      NNReal.coe_le_coe.2 (min_le_left (⟨δ₁, hδ₁.le⟩ : ℝ≥0) (1 / 2)),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨N, e, he⟩ := exists_isVertexNumbering hK₂
  have hcf₂ : IsCutAlong K₂ f X := hcf.of_exists_face hK₂sub.exists_face
  obtain ⟨n, ⟨⟨hLip, hbd⟩, hn⟩, hmem'⟩ :=
    (((hf₂.eventually_lipschitzWith_displacement hφ he hβ hβc hβt
      (hβV'.trans (interior_maximal (hK₂sub.space_eq ▸ hVf) hV)) hδ0).and
      (eventually_gt_atTop 0)).and (eventually_displacement_mem (φ := φ) hf₂ he hcf₂ hβc hβt
        (hβV'.trans (hK₂sub.space_eq ▸ hVf)))).exists
  set su₂ := secantMap K₂ e n fun y => φ (f y)
  set D : F → F := fun q => β q • (su₂ (invFunOn f K₂.space (φ.symm q)) - q)
  have hD0 : ∀ q ∉ tsupport β, D q = 0 := fun q hq => by
    simp [D, image_eq_zero_of_notMem_tsupport hq]
  obtain ⟨Φ, hΦfix, hΦ, hΦh, hΦX⟩ := exists_homeomorph_isotopic_displacement φ hβc hβt hLip hδ1
    hD0 (X := X) (hXφ.imp_right fun ⟨Λ, hΛ⟩ => ⟨Λ, hΛ, hmem' Λ hΛ⟩)
  have hsu₂ : IsPiecewiseAffineOn su₂ K₂.space := isPiecewiseAffineOn_secantMap he hK₂ _
  obtain ⟨K₃, hK₃, hK₃sub, hK₃aff⟩ := exists_isSubdivision_eqOn_vertexMap hK₂ hsu₂
  have hf₂' := hf₂.of_isSubdivision hK₃ hK₃sub
  have hf₃ : IsC1Complex 𝔄 K₃ (Φ ∘ f) := by
    refine hf₂'.displace hat hφ hβc hβt hLip hδ1 hD0 hΦfix hΦ fun s hs x hx hxs _ => ?_
    have hsK : convexHull ℝ (s : Set E) ⊆ K₂.space :=
      hK₃sub.space_eq ▸ K₃.convexHull_subset_space hs
    obtain ⟨a, ha⟩ := exists_affine_interpolation (K₃.indep hs) su₂
    obtain ⟨A, hA, -⟩ := hf₂'.strict φ hφ s hs x hx hxs
    have hβ' := hA.comp_strict hx ((hβ.contDiffAt).hasStrictFDerivAt one_ne_zero)
    obtain ⟨B, hB⟩ := hβ'.smul ((StrictWithin.of_affine a _ x).sub hA) hx
    refine ⟨B, hB.congr_of_eqOn (inter_mem self_mem_nhdsWithin
      (((hf₂'.continuousOn.mono (K₃.convexHull_subset_space hs)) x hx).preimage_mem_nhdsWithin
        (φ.open_source.mem_nhds hxs))) fun y hy => ?_⟩
    have hya : su₂ y = a y := by
      rw [← hK₃aff (hsK hy.1), vertexMap_eq_affine hs hy.1 ha]
    simp only [D, φ.left_inv hy.2, hf₂.injOn.leftInvOn_invFunOn (hsK hy.1), hya]
  -- the set where nothing moves
  have hfix : ∀ p ∈ R, Φ p = p := by
    intro p hp
    by_cases hpA : p ∈ φ.symm '' tsupport β
    · have hps : p ∈ φ.source := hVφ (hβV' hpA)
      obtain ⟨z, hz, hzp⟩ : ∃ z ∈ K₂.space, f z = p := by
        have h : p ∈ f '' K₂.space := by
          rw [hK₂sub.space_eq]
          exact hVf (hβV' hpA)
        exact h
      refine φ.injOn (hΦ p hps).1 hps ?_
      rw [(hΦ p hps).2]
      obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
      obtain ⟨a, ha, -⟩ := hK₂aff s hs
        ⟨z, hzs, hK₂sub.space_eq ▸ hz, by rw [mem_preimage, hzp]; exact ⟨hp, hpA⟩⟩
      have hv : invFunOn f K₂.space p = z := hzp ▸ hf₂.injOn.leftInvOn_invFunOn hz
      have hexact : su₂ z = φ (f z) := secantMap_eq_of_eqOn_affine he hs ha hn hzs
      simp only [D, φ.left_inv hps, hv, hexact, hzp, sub_self, smul_zero, add_zero]
    · exact hΦfix p hpA
  -- the inverse of the second map in the chart, on a polyhedron around `Cb`
  obtain ⟨WL, hWL, hWLeq⟩ := continuousOn_iff'.1 hg.continuousOn V hV
  obtain ⟨L', hL', hL'sub, hL'aff⟩ := exists_subdivision_affine_near hg.finite hWL
    (hsu.mono inter_subset_left)
    (hg.isCompact_space.of_isClosed_subset
      (hg.continuousOn.preimage_isClosed_of_isClosed hg.isCompact_space.isClosed hCb.isClosed)
      inter_subset_left)
    fun y hy => (hWLeq.subset ⟨hCbV hy.2, hy.1⟩).1
  obtain ⟨L₀, hL₀, hL₀sp, hL₀mem⟩ := exists_subcomplex_subset hL' WL
  rw [hL'sub.space_eq] at hL₀sp
  have hL₀V : ∀ y ∈ L₀.space, g y ∈ V := fun y hy =>
    (hWLeq.superset ⟨(hL₀sp hy).2, (hL₀sp hy).1⟩).1
  obtain ⟨-, gi, -, -, hgi, hgileft⟩ := exists_inverse_of_injOn hL₀
    (hsu.mono fun y hy => (hL₀sp hy).1) fun a ha b hb hab => by
      refine hg.injOn (hL₀sp ha).1 (hL₀sp hb).1
        (φ.injOn (hVφ (hL₀V a ha)) (hVφ (hL₀V b hb)) ?_)
      rw [hVsu a (hL₀sp ha).1 (hL₀V a ha), hVsu b (hL₀sp hb).1 (hL₀V b hb), hab]
  refine ⟨K₃, Φ, interior R ∪ Φ '' (φ.source ∩ φ ⁻¹' V₂) ∩ interior Cb,
    (hcf₂.of_exists_face hK₃sub.exists_face).comp (fun p hp => (hΦX p).2 hp) fun p => (hΦX p).1,
    hΦX, hf₃,
    hK₃sub.space_eq.trans hK₂sub.space_eq, hΦh.mono (compl_subset_compl.2 hβV'),
    fun p hp => hΦfix p fun h => hp (hβV' h),
    isOpen_interior.union ((Φ.isOpenMap _
      (φ.continuousOn.isOpen_inter_preimage φ.open_source hV₂)).inter isOpen_interior),
    hCR.trans subset_union_left, fun p hp => Or.inr ⟨?_, hCCb hp⟩, ?_⟩
  · refine hclose₁ Φ hΦfix (fun p hp => ⟨(hΦ p hp).1, ?_⟩) hp
    rw [(hΦ p hp).2, add_sub_cancel_left]
    exact (hbd _).trans hδ₁'
  refine isPiecewiseAffineOn_of_locally fun z hz => ?_
  have hspace : K₃.space = K.space := hK₃sub.space_eq.trans hK₂sub.space_eq
  rcases hz.2 with hzR | hzC
  · obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hf₃.continuousOn (interior R) isOpen_interior
    refine ⟨O, hO, (hOeq.subset ⟨hzR, hz.1⟩).1, ?_⟩
    have key : ∀ w ∈ K₃.space ∩ (Φ ∘ f) ⁻¹'
        (interior R ∪ Φ '' (φ.source ∩ φ ⁻¹' V₂) ∩ interior Cb) ∩ O,
        f w ∈ U ∧ Φ (f w) = f w := fun w hw => by
      have hwR : Φ (f w) ∈ R := interior_subset (hOeq.superset ⟨hw.2, hw.1.1⟩).1
      have h := Φ.injective (hfix _ hwR)
      exact ⟨h ▸ hRU hwR, h⟩
    exact (hτ.mono fun w hw => ⟨hspace ▸ hw.1.1, (key w hw).1⟩).congr
      fun w hw => congrArg (invFunOn g L.space) (key w hw).2
  · obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hf₃.continuousOn
      (Φ '' (φ.source ∩ φ ⁻¹' V₂) ∩ interior Cb) ((Φ.isOpenMap _
        (φ.continuousOn.isOpen_inter_preimage φ.open_source hV₂)).inter isOpen_interior)
    refine ⟨O, hO, (hOeq.subset ⟨hzC, hz.1⟩).1, ?_⟩
    have key : ∀ w ∈ K₃.space ∩ (Φ ∘ f) ⁻¹'
        (interior R ∪ Φ '' (φ.source ∩ φ ⁻¹' V₂) ∩ interior Cb) ∩ O,
        invFunOn g L.space (Φ (f w)) = gi (su₂ w) ∧ su₂ w ∈ su '' L₀.space := by
      intro w hw
      have hw₂ : w ∈ K₂.space := hK₃sub.space_eq ▸ hw.1.1
      obtain ⟨⟨p, ⟨hps, hpV⟩, hpw⟩, hwC⟩ := (hOeq.superset ⟨hw.2, hw.1.1⟩).1
      have hfw : f w = p := Φ.injective hpw.symm
      have hval : φ (Φ (f w)) = su₂ w := by
        subst hfw
        rw [(hΦ _ hps).2]
        simp only [D, φ.left_inv hps, hf₂.injOn.leftInvOn_invFunOn hw₂, hV₂1 _ hpV, one_smul,
          add_sub_cancel]
      obtain ⟨hmem, hgy⟩ := hgmem (Φ (f w)) (hVf (hCbV (interior_subset hwC)))
      have hyC : invFunOn g L.space (Φ (f w)) ∈ L.space ∩ g ⁻¹' Cb :=
        ⟨hmem, by rw [mem_preimage, hgy]; exact interior_subset hwC⟩
      have hy0 : invFunOn g L.space (Φ (f w)) ∈ L₀.space := by
        obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1
          (hL'sub.space_eq.symm ▸ hmem : invFunOn g L.space (Φ (f w)) ∈ L'.space)
        obtain ⟨-, -, hsW⟩ := hL'aff s hs ⟨_, hys, hyC⟩
        exact L₀.convexHull_subset_space (hL₀mem s hs hsW) hys
      have hsuy : su (invFunOn g L.space (Φ (f w))) = su₂ w := by
        rw [← hVsu _ hmem (hL₀V _ hy0), hgy, hval]
      exact ⟨by rw [← hsuy, hgileft hy0], ⟨_, hy0, hsuy⟩⟩
    exact (hgi.comp (hsu₂.mono fun w hw => hK₃sub.space_eq ▸ hw.1.1)
      fun w hw => (key w hw).2).congr fun w hw => (key w hw).1

/-- Two complexes of class `C¹` compatible over an open set, both cut along a set flat in a chart,
become compatible over a further compact part of it by isotopies supported there that keep the
set. -/
theorem exists_compatible_step_keeping (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfg : f '' K.space ⊆ g '' L.space)
    {U : Set M} (hU : IsOpen U) (hτ : IsCompatibleOn K f L g U)
    {C₀ : Set M} (hC₀ : IsCompact C₀) (hC₀U : C₀ ⊆ U) {φ : OpenPartialHomeomorph M F}
    (hφ : φ ∈ 𝔄) {O : Set M} (hO : IsOpen O) (hOφ : O ⊆ φ.source) (hOf : O ⊆ f '' K.space)
    {C : Set M} (hC : IsCompact C) (hCO : C ⊆ O) (hcf : IsCutAlong K f X)
    (hcg : IsCutAlong L g X)
    (hXφ : Disjoint φ.source X ∨ ∃ Λ : Submodule ℝ F, ∀ p ∈ φ.source, p ∈ X ↔ φ p ∈ Λ) :
    ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂) (Φ Γ : M ≃ₜ M) (U₁ : Set M),
      IsCutAlong K₁ (Φ ∘ f) X ∧ IsCutAlong L₁ (Γ ∘ g) X ∧
        (∀ p, Φ p ∈ X ↔ p ∈ X) ∧ (∀ p, Γ p ∈ X ↔ p ∈ X) ∧
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        K₁.space = K.space ∧ L₁.space = L.space ∧
        IsIsotopicToIdRel Oᶜ Φ ∧ IsIsotopicToIdRel Oᶜ Γ ∧
        (∀ p ∉ O, Φ p = p) ∧ (∀ p ∉ O, Γ p = p) ∧
        IsOpen U₁ ∧ C₀ ∪ C ⊆ U₁ ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U₁ := by
  obtain ⟨K₁, L₁, Φ, Γ, su, U₁, V, hcf₁, hcg₁, hΦX, hΓX, hf₁, hg₁, hK₁, hL₁, hΦ, hΓ, hU₁,
    hC₀₁, hτ₁, hΦO, hΓO, hV, hCV, hVφ, hVO, hsu, hVsu⟩ :=
    exists_affine_in_chart_keeping hat hf hg hfg hU hτ hC₀ hC₀U hφ hO hOφ hOf hC hCO hcf hcg hXφ
  have hfK : (Φ ∘ f) '' K₁.space = f '' K.space := by
    rw [image_comp, hK₁, image_eq_of_fixed_outside Φ hΦO hOf]
  have hgL : (Γ ∘ g) '' L₁.space = g '' L.space := by
    rw [image_comp, hL₁, image_eq_of_fixed_outside Γ hΓO (hOf.trans hfg)]
  obtain ⟨K₂, Φ', U₂, hcf₂, hΦ'X, hf₂, hK₂, hΦ', hΦ'V, hU₂, hC₀₂, hC₂, hτ₂⟩ :=
    exists_compatible_of_affine_keeping hat hf₁ hg₁ (hfK.trans_subset (hfg.trans hgL.superset))
      hU₁ hτ₁ hC₀ hC₀₁ hφ hC hV hCV hVφ (hfK.symm ▸ hVO.trans hOf) hsu hVsu hcf₁ hXφ
  refine ⟨K₂, L₁, Φ.trans Φ', Γ, U₂, hcf₂, hcg₁,
    fun p => (hΦ'X (Φ p)).trans (hΦX p), hΓX, hf₂, hg₁, hK₂.trans hK₁, hL₁,
    hΦ.trans (hΦ'.mono (compl_subset_compl.2 hVO)), hΓ,
    fun p hp => ?_, hΓO, hU₂, union_subset hC₀₂ hC₂, hτ₂⟩
  rw [Homeomorph.trans_apply, hΦO p hp, hΦ'V p fun h => hp (hVO h)]


end SpineCalculus
