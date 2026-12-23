import Canon.Published2.ReductionSystem
import Canon.Surface.NielsenThurstonTypes.Sanity

/-!
# Tests for reduction systems

A homeomorphism permutes the isotopy classes of the curves of a reduction system, possibly moving
all of them, and isotopic homeomorphisms have the same reduction systems. A reducible mapping class
has one. On the torus the longitude is a reduction system for a Dehn twist, and the meridian is none
for the exchange of the two factors.
-/

namespace Published2.ReductionSystemTests

open Set Surface Topology
open scoped Manifold

section General

variable {S : Type*} [TopologicalSpace S] {f g : S ≃ₜ S} {𝒞 : Set (Set S)}

/-- Every essential multicurve is a reduction system for the identity map. -/
theorem isReductionSystem_refl_iff :
    IsReductionSystem (.refl S) 𝒞 ↔ IsEssentialMulticurve 𝒞 :=
  ⟨fun h => h.1, fun h => ⟨h, fun C hC => ⟨C, hC, by simpa using IsotopicB.refl C⟩⟩⟩

/-- The homeomorphism permutes the isotopy classes of the curves. -/
theorem exists_perm (h : IsReductionSystem f 𝒞) :
    ∃ σ : Equiv.Perm 𝒞, ∀ C : 𝒞, IsotopicB (f '' C) (σ C : Set S) := by
  choose τ hτ hτ' using h.2
  have : Finite 𝒞 := h.1.2.1
  have hinj : Function.Injective fun C : 𝒞 => (⟨τ C C.2, hτ C C.2⟩ : 𝒞) := fun C D hCD => by
    by_contra hne
    refine (h.1.2.2.2 C.2 D.2 fun h => hne (Subtype.ext h)).2 ?_
    have e : τ C C.2 = τ D D.2 := congrArg Subtype.val hCD
    have h₁ := (hτ' C C.2).trans (e ▸ (hτ' D D.2).symm)
    simpa [image_image] using h₁.image f.symm
  exact ⟨.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun C => hτ' C C.2⟩

/-- A reduction system for a homeomorphism is one for its inverse. -/
theorem symm (h : IsReductionSystem f 𝒞) : IsReductionSystem f.symm 𝒞 := by
  obtain ⟨σ, hσ⟩ := exists_perm h
  refine ⟨h.1, fun C hC => ⟨σ.symm ⟨C, hC⟩, (σ.symm ⟨C, hC⟩).2, ?_⟩⟩
  have := (hσ (σ.symm ⟨C, hC⟩)).symm.image f.symm
  simpa [image_image] using this

/-- Isotopic homeomorphisms have the same reduction systems. -/
theorem of_isotopicThrough (h : IsReductionSystem f 𝒞) (hfg : Homeomorph.IsotopicThrough ⊤ f g) :
    IsReductionSystem g 𝒞 := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hfg
  refine ⟨h.1, fun C hC => (h.2 C hC).imp fun D hD => ⟨hD.1, IsotopicB.trans (.symm ?_) hD.2⟩⟩
  refine ⟨fun p => F (p.1, f.symm p.2.1), by fun_prop, fun t => ?_, fun x => by simp [h0], ?_⟩
  · obtain ⟨k, -, hk⟩ := hF t
    simp only [← hk]
    exact k.isEmbedding.comp (f.symm.isEmbedding.comp IsEmbedding.subtypeVal)
  · ext y
    constructor
    · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [h1]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨f x, x, hx, rfl⟩, by simp [h1]⟩

end General

/-- A reducible mapping class has a representative with a reduction system. -/
theorem exists_isReductionSystem {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)} (h : IsReducibleClass f) :
    ∃ φ : homeoGroup o (∅ : Set S), QuotientGroup.mk φ = f ∧
      ∃ 𝒞 : Set (Set S), IsReductionSystem (φ : S ≃ₜ S) 𝒞 := by
  obtain ⟨φ, hφ, 𝒞, h𝒞, h⟩ := NielsenThurstonTypesSanity.exists_permutes_of_isReducibleClass h
  exact ⟨φ, hφ, 𝒞, h𝒞, h⟩

/-- The longitude of the torus is a reduction system for the Dehn twist along it. -/
theorem isReductionSystem_shear :
    IsReductionSystem CurveGraphSanity.shear {{p : Circle × Circle | p.1 = 1}} := by
  refine ⟨⟨singleton_nonempty _, finite_singleton _, fun C hC =>
    hC ▸ CurveGraphSanity.isEssentialCurve_longitude, pairwise_singleton _ _⟩, ?_⟩
  rintro _ rfl
  refine ⟨_, rfl, ?_⟩
  have : CurveGraphSanity.shear '' {p : Circle × Circle | p.1 = 1} = {p | p.1 = 1} := by
    ext p
    exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hp => ⟨p, hp, Prod.ext rfl
      (by simp [CurveGraphSanity.shear, show p.1 = 1 from hp])⟩⟩
  rw [this]
  exact .refl _

/-- The meridian of the torus is no reduction system for the exchange of the two factors. -/
theorem not_isReductionSystem_prodComm :
    ¬ IsReductionSystem (Homeomorph.prodComm Circle Circle) {{p | p.2 = 1}} := fun h => by
  obtain ⟨_, rfl, h'⟩ := h.2 _ rfl
  refine not_isotopic_torus_meridian_longitude (h'.symm.trans ?_)
  convert IsotopicB.refl _
  ext p
  exact ⟨fun hp => ⟨(p.2, p.1), hp, rfl⟩, fun ⟨q, hq, h⟩ => h ▸ hq⟩

/-- A circle in the plane is no reduction system, not even for the identity map. -/
theorem not_isReductionSystem_sphere :
    ¬ IsReductionSystem (.refl ℂ) {Metric.sphere 0 1} := fun h =>
  (h.1.2.2.1 _ rfl).2.1 (h.1.2.2.1 _ rfl).1.boundsDisk_complex

/-- A homeomorphism may move all the curves of a reduction system. -/
theorem exists_forall_not_isotopicB :
    ∃ (S : Type) (_ : TopologicalSpace S) (f : S ≃ₜ S) (𝒞 : Set (Set S)),
      IsReductionSystem f 𝒞 ∧ ∀ C ∈ 𝒞, ¬ IsotopicB (f '' C) C := by
  obtain ⟨f, hf, h⟩ := NielsenThurstonTypesSanity.exists_isReducibleClass_permuting
  obtain ⟨φ, hφ, 𝒞, h𝒞⟩ := exists_isReductionSystem hf
  exact ⟨_, _, φ.1, 𝒞, h𝒞, fun C hC => h φ hφ C (h𝒞.1.2.2.1 C hC).1.isConnected⟩

end Published2.ReductionSystemTests
