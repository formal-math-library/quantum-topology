import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Step
import Canon.Topology.ThreeManifold.Moise.Proofs.Whitehead.Triangulation
import Canon.Lemmas.Topology.DisjointlySupportedHomeomorph

/-!
# Compatibility of triangulations of class `C¹`, one compact set at a time

Two triangulations of class `C¹` are compatible over a set when on every face of the first the
change to the second is piecewise affine over it.  They become compatible over one more compact
part of a chart by displacements supported nearby: only finitely many faces take part.  So they do
over any compact set, and over a whole locally finite family of compact sets with disjoint
neighbourhoods at once.

## Main definitions

* `Canon.IsFacewiseCompatibleOn`: compatibility over a set, face by face.

## Main results

* `Canon.IsC1Triangulation.exists_compatible_family`
-/

open Set Filter Geometry Metric Function
open scoped Topology

namespace Canon

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M}
  {U U' : Set M}

/-- On each face of `K` the change from `f` to the map `g` of `L` is piecewise affine over `U`. -/
def IsFacewiseCompatibleOn (K : SimplicialComplex ℝ E) (f : E → M) (L : SimplicialComplex ℝ E₂)
    (g : E₂ → M) (U : Set M) : Prop :=
  ∀ s ∈ K.faces,
    IsPiecewiseAffineOn (fun z => invFunOn g L.space (f z)) (convexHull ℝ (s : Set E) ∩ f ⁻¹' U)

/-- Maps with the values of the given ones near a point are compatible there, as these are. -/
theorem isFacewiseCompatibleOn_of_locally (hfc : ∀ s ∈ K.faces,
      ContinuousOn f (convexHull ℝ (s : Set E))) (hg : BijOn g L.space univ)
    (h : ∀ p ∈ U', ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ s ∈ K.faces,
      ∃ τ, IsPiecewiseAffineOn τ (convexHull ℝ (s : Set E) ∩ f ⁻¹' W) ∧
        ∀ z ∈ convexHull ℝ (s : Set E), f z ∈ W → τ z ∈ L.space ∧ g (τ z) = f z) :
    IsFacewiseCompatibleOn K f L g U' := by
  intro s hs
  refine isPiecewiseAffineOn_of_locally fun z hz => ?_
  obtain ⟨W, hW, hzW, hτ⟩ := h (f z) hz.2
  obtain ⟨τ, hτ, hval⟩ := hτ s hs
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 (hfc s hs) W hW
  refine ⟨O, hO, (hOeq.subset ⟨hzW, hz.1⟩).1, (hτ.mono fun w hw => ⟨hw.1.1,
    (hOeq.superset ⟨hw.2, hw.1.1⟩).1⟩).congr fun w hw => ?_⟩
  obtain ⟨hmem, heq⟩ := hval w hw.1.1 (hOeq.superset ⟨hw.2, hw.1.1⟩).1
  simp only [← heq]
  exact hg.injOn.leftInvOn_invFunOn hmem

/-- Displacements which fix a region pointwise keep the compatibility there. -/
theorem IsFacewiseCompatibleOn.exists_change_of_fixed (hc : IsFacewiseCompatibleOn K f L g U)
    (hg : BijOn g L.space univ) {Φ Γ : M ≃ₜ M} {W : Set M} (hWU : W ⊆ U)
    (hΦ : ∀ p ∈ W, Φ p = p) (hΓ : ∀ p ∈ W, Γ p = p) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ τ, IsPiecewiseAffineOn τ (convexHull ℝ (s : Set E) ∩ (Φ ∘ f) ⁻¹' W) ∧
      ∀ z ∈ convexHull ℝ (s : Set E), (Φ ∘ f) z ∈ W →
        τ z ∈ L.space ∧ (Γ ∘ g) (τ z) = (Φ ∘ f) z := by
  have hfix : ∀ z, Φ (f z) ∈ W → f z = Φ (f z) := fun z hz => (Φ.injective (hΦ _ hz)).symm
  refine ⟨_, (hc s hs).mono fun z hz => ⟨hz.1, ?_⟩, fun z _ hz => ?_⟩
  · change f z ∈ U
    rw [hfix z hz.2]
    exact hWU hz.2
  · have hmem : f z ∈ g '' L.space := hg.image_eq.symm ▸ mem_univ _
    refine ⟨invFunOn_mem hmem, ?_⟩
    change Γ (g (invFunOn g L.space (f z))) = Φ (f z)
    rw [invFunOn_eq hmem]
    exact ((congrArg Γ (hfix z hz)).trans (hΓ _ hz))

namespace IsC1Triangulation

variable [FiniteDimensional ℝ F] {𝔄 : Set (OpenPartialHomeomorph M F)}

/-- Two triangulations of class `C¹` compatible over a neighbourhood of a closed set become
compatible also over a compact part of a chart, after displacements supported in a relatively
compact open set of the chart. -/
theorem exists_compatible_chart [T2Space M] [LocallyCompactSpace M] (hat : IsC1Atlas 𝔄)
    (hf : IsC1Triangulation 𝔄 K f) (hg : IsC1Triangulation 𝔄 L g) (hU : IsOpen U)
    (hc : IsFacewiseCompatibleOn K f L g U) {C₀ : Set M} (hC₀ : IsClosed C₀) (hC₀U : C₀ ⊆ U)
    {φ : OpenPartialHomeomorph M F} (hφ : φ ∈ 𝔄) {O : Set M} (hO : IsOpen O)
    (hOφ : O ⊆ φ.source) (hOc : IsCompact (closure O)) {C : Set M} (hC : IsCompact C)
    (hCO : C ⊆ O) :
    ∃ (Φ Γ : M ≃ₜ M) (U₁ : Set M), (∀ p ∉ O, Φ p = p) ∧ (∀ p ∉ O, Γ p = p) ∧
      IsC1Triangulation 𝔄 K (Φ ∘ f) ∧ IsC1Triangulation 𝔄 L (Γ ∘ g) ∧
      IsOpen U₁ ∧ C₀ ∪ C ⊆ U₁ ∧ IsFacewiseCompatibleOn K (Φ ∘ f) L (Γ ∘ g) U₁ := by
  classical
  obtain ⟨Q, hQ, hOQ⟩ := exists_compact_superset hOc
  -- the finitely many faces which take part
  set SK : Set (Finset E) := {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ Q).Nonempty}
  have hSK : SK.Finite := hf.finite_meet Q hQ
  set X : Set E := ⋃ s ∈ SK, convexHull ℝ (s : Set E)
  have hfX : IsCompact (f '' X) := by
    rw [image_iUnion₂]
    exact hSK.isCompact_biUnion fun s hs => (s.finite_toSet.isCompact_convexHull
      (𝕜 := ℝ)).image_of_continuousOn (hf.continuousOn s hs.1)
  set SL : Set (Finset E₂) := {t ∈ L.faces | (g '' convexHull ℝ (t : Set E₂) ∩ f '' X).Nonempty}
  have hSL : SL.Finite := hg.finite_meet _ hfX
  have hQX : ∀ z ∈ K.space, f z ∈ Q → z ∈ X := fun z hz hzQ => by
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
    exact mem_iUnion₂.2 ⟨s, ⟨hs, f z, mem_image_of_mem f hzs, hzQ⟩, hzs⟩
  have hQf : Q ⊆ f '' X := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := hf.bijOn.surjOn (mem_univ p)
    exact mem_image_of_mem f (hQX z hz hp)
  have hOQ' : O ⊆ Q := subset_closure.trans (hOQ.trans interior_subset)
  obtain ⟨E₀, R, K₀, hE₀, hR, hf₀, hSKE, hK₀⟩ :=
    hf.exists_localModel hSK fun s hs => hs.1
  obtain ⟨E₀₂, R₂, L₀, hE₀₂, hR₂, hg₀, hSLE, hL₀⟩ :=
    hg.exists_localModel hSL fun s hs => hs.1
  have hXE : X ⊆ E₀ := iUnion₂_subset hSKE
  have hRval : ∀ x ∈ E₀, (R x : E) = x := fun x hx => congrArg Subtype.val (hR ⟨x, hx⟩)
  have hf₀X : (f ∘ Subtype.val) '' K₀.space = f '' X := by
    rw [hK₀, image_comp]
    congr 1
    exact Subtype.image_preimage_coe _ _ |>.trans (inter_eq_right.2 hXE)
  -- the points of the second complex over the first
  have hLX : ∀ p ∈ f '' X, ∃ y : E₀₂, y ∈ L₀.space ∧ g y = p := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := hg.bijOn.surjOn (mem_univ p)
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    have htS : t ∈ SL := ⟨ht, g y, mem_image_of_mem g hyt, hp⟩
    exact ⟨⟨y, hSLE t htS hyt⟩, hL₀ ▸ mem_iUnion₂.2 ⟨t, htS, hyt⟩, rfl⟩
  have hfg : (f ∘ Subtype.val) '' K₀.space ⊆ (g ∘ Subtype.val) '' L₀.space := by
    rw [hf₀X]
    exact fun p hp => hLX p hp
  -- compatibility of the finite complexes
  have hval : ∀ z : E₀, z ∈ K₀.space → invFunOn (g ∘ Subtype.val) L₀.space (f z) =
      R₂ (invFunOn g L.space (f z)) := fun z hz => by
    obtain ⟨y, hy, hgy⟩ := hLX (f z) (hf₀X ▸ ⟨z, hz, rfl⟩)
    have hyL : (y : E₀₂).1 ∈ L.space := by
      have h : (y : E₂) ∈ ⋃ t ∈ SL, convexHull ℝ (t : Set E₂) := hL₀.subset hy
      obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 h
      exact L.convexHull_subset_space ht.1 hyt
    rw [← hgy, hg.bijOn.injOn.leftInvOn_invFunOn hyL, hR₂]
    exact hg₀.injOn.leftInvOn_invFunOn hy
  have hc₀ : IsCompatibleOn K₀ (f ∘ Subtype.val) L₀ (g ∘ Subtype.val) U := by
    have := hSK.to_subtype
    refine (isPiecewiseAffineOn_of_finite_cover
      (s := fun s : SK => (Subtype.val : E₀ → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E))
      (fun s => ((s : Finset E).finite_toSet.isClosed_convexHull ℝ).preimage
        continuous_subtype_val) (fun z hz => ?_) fun s => ?_)
    · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hK₀.subset hz.1)
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hzs⟩
    · have hval' : IsPiecewiseAffineOn (Subtype.val : E₀ → E)
          (K₀.space ∩ (f ∘ Subtype.val) ⁻¹' U ∩
            Subtype.val ⁻¹' convexHull ℝ ((s : Finset E) : Set E)) :=
        isPiecewiseAffineOn_continuousAffineMap E₀.subtypeL.toContinuousAffineMap _
      exact (((isPiecewiseAffineOn_continuousAffineMap R₂.toContinuousAffineMap univ).comp
        (hc s s.2.1) fun _ _ => mem_univ _).comp hval' fun z hz => ⟨hz.2, hz.1.2⟩).congr
          fun z hz => hval z hz.1.1
  -- the step for the finite complexes
  obtain ⟨K₁, L₁, Φ, Γ, U₂, hf₁, hg₁, hK₁, hL₁, -, -, hΦ, hΓ, hU₂, hCU₂, hc₁⟩ :=
    hf₀.exists_compatible_step hat hg₀ hfg hU hc₀ (hOc.inter_left hC₀)
      (inter_subset_left.trans hC₀U) hφ hO hOφ (by rw [hf₀X]; exact hOQ'.trans hQf) hC hCO
  have hmeetK : ∀ s ∈ K.faces, (f '' convexHull ℝ (s : Set E) ∩ O).Nonempty → s ∈ SK :=
    fun s hs h => ⟨hs, h.mono (inter_subset_inter_right _ hOQ')⟩
  have hf' : IsC1Triangulation 𝔄 K (Φ ∘ f) :=
    hf.of_localModel hR hSKE hf₁ (hK₁.trans hK₀).superset hΦ hmeetK
  have hg' : IsC1Triangulation 𝔄 L (Γ ∘ g) :=
    hg.of_localModel hR₂ hSLE hg₁ (hL₁.trans hL₀).superset hΓ fun t ht h =>
      ⟨ht, h.mono (inter_subset_inter_right _ (hOQ'.trans hQf))⟩
  refine ⟨Φ, Γ, (U \ closure O) ∪ (U₂ ∩ interior Q), hΦ, hΓ, hf', hg',
    (hU.sdiff isClosed_closure).union (hU₂.inter isOpen_interior), ?_, ?_⟩
  · rintro p (hp | hp)
    · by_cases hpO : p ∈ closure O
      · exact Or.inr ⟨hCU₂ (Or.inl ⟨hp, hpO⟩), hOQ hpO⟩
      · exact Or.inl ⟨hC₀U hp, hpO⟩
    · exact Or.inr ⟨hCU₂ (Or.inr hp), hOQ (subset_closure (hCO hp))⟩
  refine isFacewiseCompatibleOn_of_locally hf'.continuousOn hg'.bijOn fun p hp => ?_
  rcases hp with hp | hp
  · exact ⟨U \ closure O, hU.sdiff isClosed_closure, hp, fun s hs =>
      hc.exists_change_of_fixed hg.bijOn sdiff_subset
        (fun q hq => hΦ q fun h => hq.2 (subset_closure h))
        (fun q hq => hΓ q fun h => hq.2 (subset_closure h)) hs⟩
  refine ⟨U₂ ∩ interior Q, hU₂.inter isOpen_interior, hp, fun s hs => ?_⟩
  refine ⟨fun z => (invFunOn (Γ ∘ g ∘ Subtype.val) L₁.space ((Φ ∘ f ∘ Subtype.val) (R z)) : E₀₂),
    ?_, ?_⟩
  · have hmem : ∀ z ∈ convexHull ℝ (s : Set E), (Φ ∘ f) z ∈ U₂ ∩ interior Q →
        R z ∈ K₁.space ∧ Φ (f (R z)) ∈ U₂ := fun z hz hzW => by
      have hfz : f z ∈ Q := by
        by_contra h
        have heq := hΦ (f z) fun h' => h (hOQ' h')
        exact h (heq ▸ interior_subset hzW.2)
      have hzX : z ∈ X := hQX z (K.convexHull_subset_space hs hz) hfz
      refine ⟨(hK₁.trans hK₀).superset ?_, ?_⟩
      · change (R z : E) ∈ X
        rwa [hRval z (hXE hzX)]
      · rw [hRval z (hXE hzX)]
        exact hzW.1
    exact (isPiecewiseAffineOn_continuousAffineMap E₀₂.subtypeL.toContinuousAffineMap univ).comp
      (hc₁.comp (isPiecewiseAffineOn_continuousAffineMap R.toContinuousAffineMap _)
        fun z hz => hmem z hz.1 hz.2) fun _ _ => mem_univ _
  · intro z hz hzW
    have hfz : f z ∈ Q := by
      by_contra h
      have heq := hΦ (f z) fun h' => h (hOQ' h')
      exact h (heq ▸ interior_subset hzW.2)
    have hzX : z ∈ X := hQX z (K.convexHull_subset_space hs hz) hfz
    obtain ⟨y, hy, hgy⟩ : Φ (f z) ∈ (Γ ∘ g ∘ Subtype.val) '' L₁.space := by
      obtain ⟨y, hy, hgy⟩ := hLX (Φ (f z)) (hQf (interior_subset hzW.2))
      rw [hL₁, image_comp Γ, image_eq_of_fixed_outside Γ hΓ
        ((hOQ'.trans hQf).trans (hf₀X.superset.trans hfg))]
      exact ⟨y, hy, hgy⟩
    have hR' : (R z : E) = z := hRval z (hXE hzX)
    simp only [comp_apply, hR', ← hgy]
    refine ⟨?_, ?_⟩
    · have h : invFunOn (Γ ∘ g ∘ Subtype.val) L₁.space (Γ (g y)) = y :=
        hg₁.injOn.leftInvOn_invFunOn hy
      simp only [comp_def] at h ⊢
      rw [h]
      obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 ((hL₁.trans hL₀).subset hy)
      exact L.convexHull_subset_space ht.1 hyt
    · have h : invFunOn (Γ ∘ g ∘ Subtype.val) L₁.space (Γ (g y)) = y :=
        hg₁.injOn.leftInvOn_invFunOn hy
      simp only [comp_def] at h ⊢
      rw [h]

/-- Compatibility over a neighbourhood of a closed set extends over any compact set, after
displacements supported in a compact part of a given open neighbourhood of the latter. -/
theorem exists_compatible_compact [T2Space M] [LocallyCompactSpace M] (hat : IsC1Atlas 𝔄)
    (hf : IsC1Triangulation 𝔄 K f) (hg : IsC1Triangulation 𝔄 L g) (hU : IsOpen U)
    (hc : IsFacewiseCompatibleOn K f L g U) {C₀ : Set M} (hC₀ : IsClosed C₀) (hC₀U : C₀ ⊆ U)
    {C V : Set M} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V)
    (hC𝔄 : ∀ p ∈ C, ∃ φ ∈ 𝔄, p ∈ φ.source) :
    ∃ (Φ Γ : M ≃ₜ M) (Q U₁ : Set M), IsCompact Q ∧ Q ⊆ V ∧ (∀ p ∉ Q, Φ p = p) ∧
      (∀ p ∉ Q, Γ p = p) ∧ IsC1Triangulation 𝔄 K (Φ ∘ f) ∧ IsC1Triangulation 𝔄 L (Γ ∘ g) ∧
      IsOpen U₁ ∧ C₀ ∪ C ⊆ U₁ ∧ IsFacewiseCompatibleOn K (Φ ∘ f) L (Γ ∘ g) U₁ := by
  classical
  have hchoice : ∀ p : C, ∃ φ ∈ 𝔄, ∃ O D : Set M, IsOpen O ∧ O ⊆ φ.source ∧
      IsCompact (closure O) ∧ closure O ⊆ V ∧ IsCompact D ∧ (p : M) ∈ interior D ∧ D ⊆ O := by
    intro p
    obtain ⟨φ, hφ, hp⟩ := hC𝔄 p p.2
    obtain ⟨A, hA, hpA, hAV⟩ := exists_compact_between (isCompact_singleton (x := (p : M)))
      (φ.open_source.inter hV) (singleton_subset_iff.2 ⟨hp, hCV p.2⟩)
    obtain ⟨D, hD, hpD, hDA⟩ :=
      exists_compact_between (isCompact_singleton (x := (p : M))) isOpen_interior hpA
    have hcl : closure (interior A) ⊆ A := closure_minimal interior_subset hA.isClosed
    exact ⟨φ, hφ, interior A, D, isOpen_interior,
      interior_subset.trans (hAV.trans inter_subset_left),
      hA.of_isClosed_subset isClosed_closure hcl, hcl.trans (hAV.trans inter_subset_right),
      hD, hpD rfl, hDA⟩
  choose φ hφ O D hO hOφ hOc hOV hD hpD hDO using hchoice
  obtain ⟨T, hT⟩ := hC.elim_finite_subcover (fun p => interior (D p))
    (fun _ => isOpen_interior) fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpD ⟨p, hp⟩⟩
  suffices h : ∀ S : Finset C, ∃ (Φ Γ : M ≃ₜ M) (U₁ : Set M),
      (∀ q ∉ ⋃ p ∈ S, closure (O p), Φ q = q) ∧ (∀ q ∉ ⋃ p ∈ S, closure (O p), Γ q = q) ∧
      IsC1Triangulation 𝔄 K (Φ ∘ f) ∧ IsC1Triangulation 𝔄 L (Γ ∘ g) ∧
      IsOpen U₁ ∧ C₀ ∪ (⋃ p ∈ S, D p) ⊆ U₁ ∧
      IsFacewiseCompatibleOn K (Φ ∘ f) L (Γ ∘ g) U₁ by
    obtain ⟨Φ, Γ, U₁, hΦ, hΓ, hf', hg', hU₁, hCU, hc'⟩ := h T
    exact ⟨Φ, Γ, _, U₁, T.finite_toSet.isCompact_biUnion fun p _ => hOc p,
      iUnion₂_subset fun p _ => hOV p, hΦ, hΓ, hf', hg', hU₁,
      (union_subset_union_right C₀ (hT.trans (iUnion₂_mono fun p _ => interior_subset))).trans hCU,
      hc'⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨Homeomorph.refl M, Homeomorph.refl M, U, fun _ _ => rfl, fun _ _ => rfl, hf, hg, hU,
      by simpa using hC₀U, hc⟩
  | insert a S _ ih =>
    obtain ⟨Φ, Γ, U₁, hΦ, hΓ, hf', hg', hU₁, hCU, hc'⟩ := ih
    obtain ⟨Φ', Γ', U₂, hΦ', hΓ', hf'', hg'', hU₂, hCU', hc''⟩ :=
      hf'.exists_compatible_chart hat hg' hU₁ hc'
        (hC₀.union (S.finite_toSet.isClosed_biUnion fun p _ => (hD p).isClosed)) hCU
        (hφ a) (hO a) (hOφ a) (hOc a) (hD a) (hDO a)
    refine ⟨Φ.trans Φ', Γ.trans Γ', U₂, fun q hq => ?_, fun q hq => ?_, hf'', hg'', hU₂, ?_, hc''⟩
    all_goals try simp only [Finset.set_biUnion_insert, mem_union, not_or] at hq
    · rw [Homeomorph.trans_apply, hΦ q hq.2, hΦ' q fun h => hq.1 (subset_closure h)]
    · rw [Homeomorph.trans_apply, hΓ q hq.2, hΓ' q fun h => hq.1 (subset_closure h)]
    · rw [Finset.set_biUnion_insert, union_comm (D a), ← union_assoc]
      exact hCU'

omit [FiniteDimensional ℝ F] in
/-- Finitely many covers of one simplex by simplices inside it have a common refinement. -/
theorem exists_common_cover (s : Finset E) {ι : Type*} [Finite ι] (P : ι → Set (Finset E))
    (hP : ∀ i, (P i).Finite) (hcov : ∀ i, convexHull ℝ (s : Set E) ⊆
      ⋃ v ∈ P i, convexHull ℝ (v : Set E))
    (hPs : ∀ i, ∀ v ∈ P i, (v : Set E) ⊆ convexHull ℝ (s : Set E)) :
    ∃ S : Set (Finset E), S.Finite ∧ convexHull ℝ (s : Set E) ⊆ ⋃ u ∈ S, convexHull ℝ (u : Set E) ∧
      ∀ u ∈ S, (u : Set E) ⊆ convexHull ℝ (s : Set E) ∧
        ∀ i, ∃ v ∈ P i, (u : Set E) ⊆ convexHull ℝ (v : Set E) := by
  classical
  set E₀ : Submodule ℝ E := Submodule.span ℝ (s : Set E)
  have hE₀ : FiniteDimensional ℝ E₀ := Module.Finite.span_of_finite ℝ s.finite_toSet
  have hsE : convexHull ℝ (s : Set E) ⊆ E₀ :=
    convexHull_min Submodule.subset_span E₀.convex
  let pre : Finset E → Finset E₀ := fun v => v.subtype (· ∈ E₀)
  have hpre : ∀ v : Finset E, (v : Set E) ⊆ E₀ → ∀ x : E₀,
      (x ∈ convexHull ℝ ((pre v : Finset E₀) : Set E₀) ↔ (x : E) ∈ convexHull ℝ (v : Set E)) := by
    intro v hv x
    have himg : E₀.subtype '' ((pre v : Finset E₀) : Set E₀) = (v : Set E) := by
      ext y
      simp only [pre, mem_image, Finset.mem_coe, Finset.mem_subtype]
      exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz, fun hy => ⟨⟨y, hv hy⟩, hy, rfl⟩⟩
    rw [← himg, ← E₀.subtype.image_convexHull]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, hzx⟩ => Subtype.ext hzx ▸ hz⟩
  obtain ⟨H, hH⟩ := exists_isSignClosed_convexHull
    (((finite_iUnion hP).image pre).insert (pre s))
  set U₀ := convexHull ℝ ((pre s : Finset E₀) : Set E₀)
  have hU₀ : IsSignClosed H U₀ := hH _ (mem_insert _ _)
  have hb : Bornology.IsBounded U₀ :=
    ((pre s).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  refine ⟨Finset.image E₀.subtype '' (signComplex H U₀).faces,
    (finite_faces_signComplex H U₀).image _, fun x hx => ?_, ?_⟩
  · obtain ⟨u, hu, hxu⟩ :=
      hU₀.exists_mem_openFace hb (x := ⟨x, hsE hx⟩) ((hpre s Submodule.subset_span _).2 hx)
    refine mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hu, ?_⟩
    rw [Finset.coe_image, ← E₀.subtype.image_convexHull]
    exact ⟨_, openFace_subset_convexHull u hxu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hus : convexHull ℝ (u : Set E₀) ⊆ U₀ := fun y hy =>
      (hU₀.space_signComplex hb).subset ((signComplex H U₀).convexHull_subset_space hu hy)
    refine ⟨fun z hz => ?_, fun i => ?_⟩
    · simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact (hpre s Submodule.subset_span y).1 (hus (subset_convexHull ℝ _ hy))
    obtain ⟨y, hy⟩ := openFace_nonempty (SimplicialComplex.nonempty_of_mem_faces hu)
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1
      (hcov i ((hpre s Submodule.subset_span y).1 (hus (openFace_subset_convexHull u hy))))
    have hvE : (v : Set E) ⊆ E₀ := (hPs i v hv).trans hsE
    have huv := convexHull_subset_of_openFace_inter
      (hH _ (mem_insert_of_mem _ (mem_image_of_mem pre (mem_iUnion.2 ⟨i, hv⟩)))) hu
      ⟨y, hy, (hpre v hvE y).2 hyv⟩
    refine ⟨v, hv, fun z hz => ?_⟩
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hz
    obtain ⟨y', hy', rfl⟩ := hz
    exact (hpre v hvE y').1 (huv (subset_convexHull ℝ _ hy'))

omit [FiniteDimensional ℝ F] in
/-- Displacements with pairwise disjoint, locally finite supports, each of which gives a
triangulation of class `C¹`, give one together. -/
theorem of_disjoint_supports (hf : IsC1Triangulation 𝔄 K f) {ι : Type*} (T : ι → M ≃ₜ M)
    {C : ι → Set M} (hC : ∀ i, IsClosed (C i)) (hfin : LocallyFinite C)
    (hT : ∀ i, IsC1Triangulation 𝔄 K (T i ∘ f)) {H : M ≃ₜ M}
    (hH : ∀ i x, (∀ j, j ≠ i → x ∉ C j) → H x = T i x)
    (hH' : ∀ x, (∀ i, x ∉ C i) → H x = x) (hd : Pairwise (Disjoint on C)) :
    IsC1Triangulation 𝔄 K (H ∘ f) := by
  classical
  refine ⟨H.bijective.bijOn_univ.comp hf.bijOn,
    fun s hs => H.continuous.comp_continuousOn (hf.continuousOn s hs), fun A hA => ?_,
    fun s hs => ?_⟩
  · refine (hf.finite_meet (H ⁻¹' A) (H.isCompact_preimage.2 hA)).subset ?_
    rintro s ⟨hs, _, ⟨x, hx, rfl⟩, hxA⟩
    exact ⟨hs, f x, mem_image_of_mem f hx, hxA⟩
  have hsc : IsCompact (f '' convexHull ℝ (s : Set E)) :=
    (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn (hf.continuousOn s hs)
  have hJ := (hfin.finite_nonempty_inter_compact hsc).to_subtype
  choose P₁ hP₁ hcov₁ hreg₁ using fun i => (hT i).regular s hs
  obtain ⟨P₀, hP₀, hcov₀, hreg₀⟩ := hf.regular s hs
  obtain ⟨S, hS, hcov, hsub⟩ := exists_common_cover s
    (fun o : Option {i | (C i ∩ f '' convexHull ℝ (s : Set E)).Nonempty} =>
      o.elim P₀ fun i => P₁ i)
    (fun o => by cases o with | none => exact hP₀ | some i => exact hP₁ _)
    (fun o => by cases o with | none => exact hcov₀ | some i => exact hcov₁ _)
    (fun o => by
      cases o with
      | none => exact fun v hv => (hreg₀ v hv).1
      | some i => exact fun v hv => (hreg₁ _ v hv).1)
  refine ⟨S, hS, hcov, fun u hu => ⟨(hsub u hu).1, fun φ hφ x hx hxφ => ?_⟩⟩
  have hus : convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) :=
    convexHull_min (hsub u hu).1 (convex_convexHull ℝ _)
  have hfc : ContinuousWithinAt f (convexHull ℝ (u : Set E)) x :=
    ((hf.continuousOn s hs).mono hus) x hx
  have hnhds := hfc.preimage_mem_nhdsWithin (hfin.iInter_compl_mem_nhds hC (f x))
  by_cases hex : ∃ i, f x ∈ C i
  · obtain ⟨i, hi⟩ := hex
    have hsep : ∀ y, y ∈ (⋂ (j) (_ : f x ∉ C j), (C j)ᶜ) → H y = T i y := fun y hy =>
      hH i y fun j hj => mem_iInter₂.1 hy j fun h => disjoint_left.1 (hd hj) h hi
    obtain ⟨v, hv, huv⟩ :=
      (hsub u hu).2 (some ⟨i, f x, hi, mem_image_of_mem f (hus hx)⟩)
    have hreg : IsRegularOn 𝔄 (T i ∘ f) u := ((hreg₁ i v hv).2).mono huv
    have hxi : H (f x) = T i (f x) := hH i _ fun j hj h => disjoint_left.1 (hd hj) h hi
    obtain ⟨A, hA, hinj⟩ := hreg φ hφ x hx (by
      simp only [comp_apply] at hxφ ⊢
      exact hxi ▸ hxφ)
    exact ⟨A, hA.congr_of_eqOn hnhds fun y hy => by simp only [comp_apply, hsep _ hy], hinj⟩
  · obtain ⟨v, hv, huv⟩ := (hsub u hu).2 none
    have hsep : ∀ y, y ∈ (⋂ (j) (_ : f x ∉ C j), (C j)ᶜ) → H y = y := fun y hy =>
      hH' y fun j => mem_iInter₂.1 hy j fun h => hex ⟨j, h⟩
    have hxi : H (f x) = f x := hH' _ fun j h => hex ⟨j, h⟩
    obtain ⟨A, hA, hinj⟩ := ((hreg₀ v hv).2.mono huv) φ hφ x hx (by
      simp only [comp_apply] at hxφ
      exact hxi ▸ hxφ)
    exact ⟨A, hA.congr_of_eqOn hnhds fun y hy => by simp only [comp_apply, hsep _ hy], hinj⟩

/-- Compatibility over a neighbourhood of a closed set extends at once over a locally finite
family of compact sets with pairwise disjoint neighbourhoods. -/
theorem exists_compatible_family [T2Space M] [LocallyCompactSpace M] (hat : IsC1Atlas 𝔄)
    (hf : IsC1Triangulation 𝔄 K f) (hg : IsC1Triangulation 𝔄 L g) (hU : IsOpen U)
    (hc : IsFacewiseCompatibleOn K f L g U) {C₀ : Set M} (hC₀ : IsClosed C₀) (hC₀U : C₀ ⊆ U)
    {ι : Type*} {C V : ι → Set M} (hC : ∀ i, IsCompact (C i)) (hV : ∀ i, IsOpen (V i))
    (hCV : ∀ i, C i ⊆ V i) (hfin : LocallyFinite V) (hd : Pairwise (Disjoint on V))
    (hC𝔄 : ∀ i, ∀ p ∈ C i, ∃ φ ∈ 𝔄, p ∈ φ.source) :
    ∃ (Φ Γ : M ≃ₜ M) (U₁ : Set M),
      IsC1Triangulation 𝔄 K (Φ ∘ f) ∧ IsC1Triangulation 𝔄 L (Γ ∘ g) ∧
      IsOpen U₁ ∧ C₀ ∪ (⋃ i, C i) ⊆ U₁ ∧ IsFacewiseCompatibleOn K (Φ ∘ f) L (Γ ∘ g) U₁ := by
  classical
  choose T S Q U₁ hQ hQV hT hS hf₁ hg₁ hU₁ hCU₁ hc₁ using fun i =>
    hf.exists_compatible_compact hat hg hU hc hC₀ hC₀U (hC i) (hV i) (hCV i) (hC𝔄 i)
  have hQc : ∀ i, IsClosed (Q i) := fun i => (hQ i).isClosed
  have hQd : Pairwise (Disjoint on Q) := fun i j hij => (hd hij).mono (hQV i) (hQV j)
  obtain ⟨Φ, hΦ, hΦ'⟩ :=
    Homeomorph.exists_eq_of_disjoint_supports T hQc (hfin.subset hQV) hQd hT
  obtain ⟨Γ, hΓ, hΓ'⟩ :=
    Homeomorph.exists_eq_of_disjoint_supports S hQc (hfin.subset hQV) hQd hS
  have hf' := hf.of_disjoint_supports T hQc (hfin.subset hQV) hf₁ hΦ hΦ' hQd
  have hg' := hg.of_disjoint_supports S hQc (hfin.subset hQV) hg₁ hΓ hΓ' hQd
  have hsep : ∀ i, ∀ q ∈ V i, ∀ j, j ≠ i → q ∉ Q j := fun i q hq j hj h =>
    disjoint_left.1 (hd hj) (hQV j h) hq
  have hclosed : IsClosed (⋃ i, Q i) := (hfin.subset hQV).isClosed_iUnion hQc
  refine ⟨Φ, Γ, (U \ ⋃ i, Q i) ∪ ⋃ i, U₁ i ∩ V i, hf', hg',
    (hU.sdiff hclosed).union (isOpen_iUnion fun i => (hU₁ i).inter (hV i)), ?_, ?_⟩
  · rintro p (hp | hp)
    · by_cases hex : p ∈ ⋃ i, Q i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hex
        exact Or.inr (mem_iUnion.2 ⟨i, hCU₁ i (Or.inl hp), hQV i hi⟩)
      · exact Or.inl ⟨hC₀U hp, hex⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨i, hCU₁ i (Or.inr hi), hCV i hi⟩)
  refine isFacewiseCompatibleOn_of_locally hf'.continuousOn hg'.bijOn fun p hp => ?_
  rcases hp with hp | hp
  · have hfix : ∀ q ∈ U \ ⋃ i, Q i, ∀ i, q ∉ Q i := fun q hq i h => hq.2 (mem_iUnion_of_mem i h)
    exact ⟨_, hU.sdiff hclosed, hp, fun s hs => hc.exists_change_of_fixed hg.bijOn sdiff_subset
      (fun q hq => hΦ' q (hfix q hq)) (fun q hq => hΓ' q (hfix q hq)) hs⟩
  obtain ⟨i, hpi⟩ := mem_iUnion.1 hp
  refine ⟨_, (hU₁ i).inter (hV i), hpi, fun s hs => ?_⟩
  -- over the neighbourhood the glued maps are those of the member
  have hkey : ∀ (H : M ≃ₜ M) (A : ι → M ≃ₜ M), (∀ j, ∀ q ∉ Q j, A j q = q) →
      (∀ q, (∀ j, j ≠ i → q ∉ Q j) → H q = A i q) →
      ∀ q, H q ∈ V i → H q = A i q := by
    intro H A hA hH q hq
    by_cases hqi : ∀ j, j ≠ i → q ∉ Q j
    · exact hH q hqi
    · obtain ⟨q', hq'⟩ := (A i).surjective (H q)
      have hq'V : q' ∈ V i := by
        by_contra h
        exact h ((hA i q' fun h' => h (hQV i h')).symm.trans hq' ▸ hq)
      have heq : H q' = H q := (hH q' (hsep i q' hq'V)).trans hq'
      exact absurd (H.injective heq ▸ hsep i q' hq'V) hqi
  refine ⟨_, (hc₁ i s hs).mono fun z hz => ⟨hz.1, ?_⟩, fun z _ hz => ?_⟩
  · have h : Φ (f z) = T i (f z) := hkey Φ T hT (fun q hq => hΦ i q hq) _ hz.2.2
    change T i (f z) ∈ U₁ i
    rw [← h]
    exact hz.2.1
  · have h : Φ (f z) = T i (f z) := hkey Φ T hT (fun q hq => hΦ i q hq) _ hz.2
    have hmem : T i (f z) ∈ (S i ∘ g) '' L.space := (hg₁ i).bijOn.image_eq.symm ▸ mem_univ _
    set y := invFunOn (S i ∘ g) L.space ((T i ∘ f) z)
    have hy : S i (g y) = T i (f z) := invFunOn_eq hmem
    refine ⟨invFunOn_mem hmem, ?_⟩
    have hgy : g y ∈ V i := by
      by_contra hn
      have h' := hS i (g y) fun h' => hn (hQV i h')
      rw [hy] at h'
      exact hn (h' ▸ h ▸ hz.2)
    change Γ (g y) = Φ (f z)
    rw [hΓ i _ (hsep i _ hgy), hy, h]

end IsC1Triangulation

end Canon
