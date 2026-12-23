/-
A class reducible off a periodic orbit: it reduces on the closed surface or the orbit shrinks.
-/
import Canon.Lemmas.Surface.CurveGraph.MulticurvePeriodic
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Punctured
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Orbit

/-!
# Reducible off a periodic orbit

Let `φ` be a homeomorphism of a closed surface of genus at least one and `Q` a periodic orbit, and
suppose that a homeomorphism of the complement homotopic to `φ` there carries an essential
multicurve to an isotopic one.  Then `φ` reduces on the closed surface, or a map isotopic to `φ`
has an orbit with fewer points, as in `Surface.HasSmallerOrbit`.  The curves which survive in the
closed surface give the reduction, and if none survives the orbit shrinks.

## Main results

* `Surface.exists_multicurve_or_hasSmallerOrbit`: the alternative.
* `Surface.isReducibleClass_or_hasSmallerOrbit`: the same for mapping classes.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- Homotopic homeomorphisms carry a curve to freely homotopic curves. -/
theorem CurveHomotopic.of_homotopic {X : Type*} [TopologicalSpace X] (e e' : X ≃ₜ X)
    (h : (e : C(X, X)).Homotopic e') {C : Set X} (hC : IsSimpleClosedCurve C) :
    CurveHomotopic (e '' C) (e' '' C) := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  exact ⟨(e : C(X, X)).comp ⟨γ, hγ.continuous⟩, (e' : C(X, X)).comp ⟨γ, hγ.continuous⟩,
    e.isEmbedding.comp hγ, range_comp e γ, e'.isEmbedding.comp hγ, range_comp e' γ,
    h.comp (.refl _)⟩

/-- The standard surface of positive genus is not simply connected. -/
theorem not_simplyConnectedSpace_standard {g : ℕ} (hg : 1 ≤ g) :
    ¬ SimplyConnectedSpace (standard g) := fun _ =>
  not_nullhomotopic_holeLoop g ⟨0, hg⟩
    (CurveSystem.nullhomotopic_of_simplyConnectedSpace (holeLoop g ⟨0, hg⟩))

section Smooth

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- The alternative on a closed oriented smooth surface. -/
theorem exists_multicurve_or_hasSmallerOrbit_of_smooth (o : Manifold.Orientation (𝓡 2) M)
    (hM : ¬ SimplyConnectedSpace M) (φ : M ≃ₜ M) {Q : Set M} (hQ : Q.Finite) (hφQ : φ '' Q = Q)
    (horb : ∀ q ∈ Q, ∀ q' ∈ Q, ∃ k, φ^[k] q = q') {𝒞 : Set (Set ↥Qᶜ)}
    (h𝒞 : IsEssentialMulticurve 𝒞)
    (hperm : ∀ C ∈ 𝒞, ∃ D ∈ 𝒞,
      CurveHomotopic ((↑) ⁻¹' (φ '' ((↑) '' C : Set M)) : Set ↥Qᶜ) D) :
    (∃ 𝒟 : Set (Set M), IsEssentialMulticurve 𝒟 ∧ IsotopicB (φ '' ⋃₀ 𝒟) (⋃₀ 𝒟)) ∨
      HasSmallerOrbit φ Q := by
  set 𝒞' : Set (Set M) := image ((↑) : ↥Qᶜ → M) '' 𝒞 with h𝒞'
  have hpre : ∀ C : Set ↥Qᶜ, ((↑) ⁻¹' ((↑) '' C : Set M) : Set ↥Qᶜ) = C := fun C =>
    preimage_image_eq C Subtype.val_injective
  have hsub : ∀ C ∈ 𝒞', C ⊆ Qᶜ := by
    rintro _ ⟨C, -, rfl⟩ _ ⟨z, -, rfl⟩
    exact z.2
  have hd : 𝒞'.Pairwise Disjoint := by
    rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    exact (disjoint_image_iff Subtype.val_injective).2 (h𝒞.2.2.2 hC hD fun h => hne (h ▸ rfl)).1
  have hperm' : ∀ C ∈ 𝒞', ∃ D ∈ 𝒞',
      CurveHomotopic ((↑) ⁻¹' (φ '' C) : Set ↥Qᶜ) ((↑) ⁻¹' D) := by
    rintro _ ⟨C, hC, rfl⟩
    obtain ⟨D, hD, h⟩ := hperm C hC
    exact ⟨_, mem_image_of_mem _ hD, (hpre D).symm ▸ h⟩
  by_cases hnull : ∀ C ∈ 𝒞', IsContractibleCurve C
  · refine Or.inr (exists_smaller_orbit o hM φ hQ hφQ horb (h𝒞.1.image _) (h𝒞.2.1.image _) hsub hd
      ?_ ?_ hperm' hnull)
    · rintro _ ⟨C, hC, rfl⟩
      exact (hpre C).symm ▸ h𝒞.2.2.1 C hC
    · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ h
      rw [hpre, hpre] at h
      by_contra hne
      exact (h𝒞.2.2.2 hC hD fun he => hne (he ▸ rfl)).2 h
  · push Not at hnull
    refine Or.inl (exists_essentialMulticurve_of_curveHomotopic o φ (h𝒞.2.1.image _) ?_ hd ?_
      hnull)
    · rintro _ ⟨C, hC, rfl⟩
      exact (h𝒞.2.2.1 C hC).1.image IsEmbedding.subtypeVal
    · intro C hC
      obtain ⟨D, hD, h⟩ := hperm' C hC
      refine ⟨D, hD, CurveHomotopic.of_preimage_val ?_ (hsub D hD) h⟩
      rintro _ ⟨z, hz, rfl⟩ hzQ
      obtain ⟨w, hw, hwz⟩ := hφQ.symm.subset hzQ
      exact hsub C hC hz (φ.injective hwz ▸ hw)

end Smooth

/-- An essential multicurve is carried to one by a homeomorphism of spaces. -/
theorem IsEssentialMulticurve.image_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {𝒞 : Set (Set X)} (h : IsEssentialMulticurve 𝒞) (e : X ≃ₜ Y) :
    IsEssentialMulticurve (image e '' 𝒞) := by
  refine ⟨h.1.image _, h.2.1.image _, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact (h.2.2.1 C hC).image e
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    have := h.2.2.2 hC hD fun he => hne (he ▸ rfl)
    refine ⟨(disjoint_image_iff e.injective).2 this.1, fun hi => this.2 ?_⟩
    simpa [← image_comp] using hi.image e.symm

/-- A shorter orbit is carried along a homeomorphism of spaces. -/
theorem HasSmallerOrbit.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X ≃ₜ X} {Q : Set X} (e : X ≃ₜ Y)
    (h : HasSmallerOrbit ((e.symm.trans φ).trans e) (e '' Q)) : HasSmallerOrbit φ Q := by
  obtain ⟨G, G₂, Q₂, V, ⟨hG, g0, gQ⟩, ⟨hG₂, g₂0⟩, ⟨hsub, hne, hlt, hQ₂, horb⟩,
    ⟨hV, hVQ, hψV, heq⟩, K, k0, k1, ks⟩ := h
  let c : (Y ≃ₜ Y) → (X ≃ₜ X) := fun f => (e.trans f).trans e.symm
  have hc : ∀ {H : I → Y ≃ₜ Y}, Continuous (fun p : I × Y => H p.1 p.2) →
      Continuous fun p : I × X => c (H p.1) p.2 := fun hH =>
    e.symm.continuous.comp (hH.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  have hkey : ∀ (f : Y ≃ₜ Y) (x : X),
      φ.trans (c f) x = e.symm (((e.symm.trans φ).trans e).trans f (e x)) := fun f x => by simp [c]
  have hpre : e '' (e ⁻¹' Q₂) = Q₂ := image_preimage_eq _ e.surjective
  refine ⟨fun t => c (G t), fun t => c (G₂ t), e ⁻¹' Q₂, e ⁻¹' V,
    ⟨hc hG, Homeomorph.ext fun x => by simp [c, g0], fun t q hq => by
      simp [c, gQ t (e q) (mem_image_of_mem e hq)]⟩,
    ⟨hc hG₂, Homeomorph.ext fun x => by simp [c, g₂0]⟩,
    ⟨fun x hx => by
      obtain ⟨q, hq, hqx⟩ := hsub hx
      exact e.injective hqx ▸ hq, hne.preimage e.surjective, ?_, ?_, ?_⟩,
    ⟨hV.preimage e.continuous, fun x hx hxQ => hVQ hx (mem_image_of_mem e hxQ), ?_, ?_⟩, ?_⟩
  · rwa [← ncard_image_of_injective (e ⁻¹' Q₂) e.injective, hpre,
      ← ncard_image_of_injective Q e.injective]
  · rw [show ⇑(φ.trans (c (G₂ 1))) =
      e.symm ∘ ⇑(((e.symm.trans φ).trans e).trans (G₂ 1)) ∘ e from funext (hkey _),
      image_comp, image_comp, hpre, hQ₂, e.image_symm]
  · intro x hx y hy
    obtain ⟨k, hk⟩ := horb _ hx _ hy
    have hsc : Semiconj e (φ.trans (c (G₂ 1))) (((e.symm.trans φ).trans e).trans (G₂ 1)) :=
      fun z => by rw [hkey, e.apply_symm_apply]
    exact ⟨k, e.injective (((hsc.iterate_right k) x).trans hk)⟩
  · rw [show ⇑(φ.trans (c (G 1))) =
      e.symm ∘ ⇑(((e.symm.trans φ).trans e).trans (G 1)) ∘ e from funext (hkey _),
      image_comp, image_comp, image_preimage_eq _ e.surjective, hψV, e.image_symm]
  · intro x hx
    rw [hkey, hkey, heq hx]
  · let E : ↥(e ⁻¹' Q₂)ᶜ ≃ₜ ↥Q₂ᶜ := e.subtype fun x => Iff.rfl
    refine ⟨⟨fun p => E.symm (K (p.1, E p.2)), by fun_prop⟩, fun z => ?_, fun z => ?_,
      fun t z hz => ?_⟩
    · simp [k0]
    · show e (e.symm _) ∈ V
      rw [e.apply_symm_apply]
      exact k1 _
    · show e (e.symm _) ∈ V
      rw [e.apply_symm_apply]
      exact ks t (E z) hz

/-- **Reducible off a periodic orbit of a closed surface of positive genus**: the map reduces on
the closed surface, or the orbit shrinks. -/
theorem exists_multicurve_or_hasSmallerOrbit {X : Type*} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) (hg : 1 ≤ g) (φ : X ≃ₜ X) {Q : Set X} (hQ : Q.Finite)
    (hφQ : φ '' Q = Q) (horb : ∀ q ∈ Q, ∀ q' ∈ Q, ∃ k, φ^[k] q = q')
    {𝒞 : Set (Set ↥Qᶜ)} (h𝒞 : IsEssentialMulticurve 𝒞) (χ : ↥Qᶜ ≃ₜ ↥Qᶜ)
    (hχ : ∀ z : ↥Qᶜ, (χ z : X) = φ z) (χ' : ↥Qᶜ ≃ₜ ↥Qᶜ)
    (hh : (χ : C(↥Qᶜ, ↥Qᶜ)).Homotopic χ') (hiso : IsotopicB (χ' '' ⋃₀ 𝒞) (⋃₀ 𝒞)) :
    (∃ 𝒟 : Set (Set X), IsEssentialMulticurve 𝒟 ∧ IsotopicB (φ '' ⋃₀ 𝒟) (⋃₀ 𝒟)) ∨
      HasSmallerOrbit φ Q := by
  obtain ⟨D, P, -, -, -, hP, ⟨e₀⟩⟩ := hX
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  let e : X ≃ₜ standard g := e₀.trans
    ((Homeomorph.setCongr (show _ = (univ : Set (standard g)) by simp)).trans
      (Homeomorph.Set.univ _))
  have hsT : T2Space X := e.symm.t2Space
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  have : ConnectedSpace (standard g) := by
    have := isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier g)
    exact (this : PathConnectedSpace (standard g)).connectedSpace
  let eQ : ↥Qᶜ ≃ₜ ↥(e '' Q)ᶜ := e.subtype fun x => by simp [e.injective.mem_set_image]
  set φ' := (e.symm.trans φ).trans e with hφ'
  have hφ'Q : φ' '' (e '' Q) = e '' Q := by
    rw [hφ', show ⇑((e.symm.trans φ).trans e) = e ∘ φ ∘ e.symm from rfl, ← image_comp,
      comp_assoc, comp_assoc, e.symm_comp_self, comp_id, image_comp, hφQ]
  have horb' : ∀ q ∈ e '' Q, ∀ q' ∈ e '' Q, ∃ k, φ'^[k] q = q' := by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
    obtain ⟨k, rfl⟩ := horb q hq q' hq'
    have hsc : Semiconj e φ φ' := fun z => by simp [hφ']
    exact ⟨k, (hsc.iterate_right k q).symm⟩
  rcases exists_multicurve_or_hasSmallerOrbit_of_smooth (standardOrientation g)
    (not_simplyConnectedSpace_standard hg) φ' (hQ.image e) hφ'Q horb'
    (h𝒞.image_homeomorph eQ) (by
      rintro _ ⟨C, hC, rfl⟩
      obtain ⟨C', hC', hCC'⟩ := h𝒞.exists_isotopicB χ' hiso hC
      have hscc := (h𝒞.2.2.1 C hC).1
      refine ⟨_, mem_image_of_mem _ hC', ?_⟩
      have h1 := ((CurveHomotopic.of_homotopic χ χ' hh hscc).trans
        (CurveHomotopic.of_isotopicB (hscc.image χ'.isEmbedding) hCC')).image eQ.isEmbedding
      convert h1 using 1
      ext z
      constructor
      · rintro ⟨_, ⟨w, ⟨u, hu, rfl⟩, rfl⟩, hwz⟩
        refine ⟨χ u, mem_image_of_mem _ hu, Subtype.ext ?_⟩
        rw [← hwz]
        show e (χ u : X) = φ' (e u)
        simp [hφ', hχ]
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨e u, ⟨eQ u, mem_image_of_mem _ hu, rfl⟩, ?_⟩
        show φ' (e u) = e (χ u : X)
        simp [hφ', hχ]) with ⟨𝒟, h𝒟, hi⟩ | h
  · refine Or.inl ⟨image e.symm '' 𝒟, h𝒟.image_homeomorph e.symm, ?_⟩
    have := hi.image e.symm
    rw [← image_sUnion, ← image_comp]
    convert this using 1
    rw [← image_comp]
    exact image_congr fun z _ => by simp [hφ']
  · exact Or.inr (h.of_homeomorph e)

/-- **A class reducible off a periodic orbit is reducible, or the orbit shrinks.** -/
theorem isReducibleClass_or_hasSmallerOrbit {S Sbar : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
    {o : Manifold.Orientation (𝓡 2) S} {ι : S → Sbar} {g : ℕ} (hS : IsPuncturedSurface ι g 0)
    (hg : 1 ≤ g) (φ : homeoGroup o (∅ : Set S)) {Q : Set S} (hQ : Q.Finite)
    (hφQ : φ.1 '' Q = Q) (horb : ∀ q ∈ Q, ∀ q' ∈ Q, ∃ k, φ.1^[k] q = q')
    {𝒞 : Set (Set ↥Qᶜ)} (h𝒞 : IsEssentialMulticurve 𝒞) (χ : ↥Qᶜ ≃ₜ ↥Qᶜ)
    (hχ : ∀ z : ↥Qᶜ, (χ z : S) = φ.1 z) (χ' : ↥Qᶜ ≃ₜ ↥Qᶜ)
    (hh : (χ : C(↥Qᶜ, ↥Qᶜ)).Homotopic χ') (hiso : IsotopicB (χ' '' ⋃₀ 𝒞) (⋃₀ 𝒞)) :
    IsReducibleClass (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) ∨ HasSmallerOrbit φ.1 Q := by
  obtain ⟨hT, hι, hfin, hcard⟩ := hS
  have hsurj : range ι = univ := compl_empty_iff.1 ((ncard_eq_zero hfin).1 hcard)
  let e : S ≃ₜ Sbar := hι.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hsurj).trans (Homeomorph.Set.univ Sbar))
  have hSg : IsOfType S g 0 0 := by
    obtain ⟨D, P, h1, h2, h3, h4, ⟨e'⟩⟩ := hT
    exact ⟨D, P, h1, h2, h3, h4, ⟨e.trans e'⟩⟩
  rcases exists_multicurve_or_hasSmallerOrbit hSg hg φ.1 hQ hφQ horb h𝒞 χ hχ χ' hh hiso with
    ⟨𝒟, h𝒟, hi⟩ | h
  · exact Or.inl ⟨φ, rfl, 𝒟, h𝒟, hi⟩
  · exact Or.inr h

end Surface
