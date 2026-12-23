/-
Finite generation of the Torelli group by bounding pair maps.
-/
import Canon.Lemmas.StableMappingClass.BoundingPair.Proofs.Torelli
import Canon.Lemmas.StableMappingClass.Torelli.FirstHandles
import Canon.Lemmas.StableMappingClass.Torelli.GenusChecks
import Canon.Lemmas.StableMappingClass.Torelli.Lantern
import Canon.Lemmas.StableMappingClass.Torelli.NeighbourGeneration
import Canon.Lemmas.StableMappingClass.Torelli.NormalGeneration
import Canon.Lemmas.Surface.Curve
import Canon.Surface.JohnsonHomomorphism.Proofs.FiniteGenerationGlue
import Canon.Surface.Wajnryb.Proofs.Twists.Smooth

/-!
# Finite generation, assembled in a marking

A diffeomorphism fixing the boundary carries bounding pairs to bounding pairs and conjugates
their twists.  So, in a marking that makes the mapping class group the stabiliser of the surface
word, one bounding pair map acting as a conjugate of a standard one of genus one and finitely
many conjugates of it generating all give Johnson's finite generation theorem.

## Main results

* `StableMappingClass.isBoundingPair_image`
* `StableMappingClass.exists_boundingPairMap_conj`
* `StableMappingClass.exists_boundingPairMaps_closure_eq_of_certificate`
-/

open scoped Manifold ContDiff
open Set Function
open Surface (IsBoundingPair IsPositiveDehnTwist Mod torelliGroup)
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass

/-- A homeomorphism carries bounding pairs to bounding pairs. -/
theorem isBoundingPair_image {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X) {a b : Set X}
    (h : IsBoundingPair a b) : IsBoundingPair (e '' a) (e '' b) := by
  obtain ⟨ha, hb, hab, hca, hcb, hsep, hiso⟩ := h
  refine ⟨Surface.IsSimpleClosedCurve.image ha e.isEmbedding,
    Surface.IsSimpleClosedCurve.image hb e.isEmbedding,
    (disjoint_image_iff e.injective).2 hab, ?_, ?_, ?_, ?_⟩
  · rw [← image_compl_eq e.bijective]
    exact hca.image e e.continuous.continuousOn
  · rw [← image_compl_eq e.bijective]
    exact hcb.image e e.continuous.continuousOn
  · rw [← image_union, ← image_compl_eq e.bijective]
    exact (Nat.card_congr (e.image (a ∪ b)ᶜ).connectedComponentsEquiv).symm.trans hsep
  · rintro ⟨h, hh, h0, ⟨C, hC, hout⟩, h1⟩
    refine hiso ⟨fun t => (e.trans (h t)).trans e.symm, ?_, ?_,
      ⟨e.symm '' C, hC.image e.symm.continuous, fun t x hx => ?_⟩, ?_⟩
    · exact e.symm.continuous.comp
        (hh.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
    · ext x
      simp [h0]
    · have hxC : e x ∉ C := fun hm => hx ⟨e x, hm, e.symm_apply_apply x⟩
      simp [hout t _ hxC]
    · rw [show ⇑((e.trans (h 1)).trans e.symm) = e.symm ∘ h 1 ∘ e from rfl, image_comp, image_comp,
        h1, ← image_comp, e.symm_comp_self, image_id]

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- A conjugate of a bounding pair map in the interior is such a map. -/
theorem exists_boundingPairMap_conj (φ : Mod o (∅ : Set S)) {a b : Set S}
    {Ta Tb : Mod o (∅ : Set S)} (hab : IsBoundingPair a b)
    (hd : Disjoint (a ∪ b) ((𝓡∂ 2).boundary S)) (ha : IsPositiveDehnTwist o ∅ a Ta)
    (hb : IsPositiveDehnTwist o ∅ b Tb) :
    ∃ (a' b' : Set S) (Ta' Tb' : Mod o (∅ : Set S)),
      IsBoundingPair a' b' ∧ Disjoint (a' ∪ b') ((𝓡∂ 2).boundary S) ∧
        IsPositiveDehnTwist o ∅ a' Ta' ∧ IsPositiveDehnTwist o ∅ b' Tb' ∧
        Ta' * Tb'⁻¹ = φ * (Ta * Tb⁻¹) * φ⁻¹ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective Ta
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective Tb
  refine ⟨(f : S ≃ₜ S) '' a, (f : S ≃ₜ S) '' b, _, _, isBoundingPair_image _ hab, ?_,
    Surface.isPositiveDehnTwist_image ha f, Surface.isPositiveDehnTwist_image hb f, ?_⟩
  · rw [← image_union, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hmem
    have hfix : (f : S ≃ₜ S) ((f : S ≃ₜ S) x) = (f : S ≃ₜ S) x := f.2.1.2 _ hmem
    rw [(f : S ≃ₜ S).injective hfix] at hmem
    exact Set.disjoint_left.1 hd hx hmem
  · simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    group

/-- Johnson's finite generation theorem, from the certificate of finitely many conjugates, one
bounding pair map acting as a standard one, and a marking that makes the mapping class group the
stabiliser of the surface word. -/
theorem exists_boundingPairMaps_closure_eq_of_certificate (hS : Surface.IsOfType S g 1 0)
    (hg : 3 ≤ g) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hinj : Injective (markedAction (o := o) hx₀ μ))
    (honto : (markedAction (o := o) hx₀ μ).range = wordStabilizer g)
    (hbase : ∃ (a b : Set S) (Ta Tb : Mod o (∅ : Set S)) (j : ℕ) (hj : j + 1 < g)
      (α : wordStabilizer g),
      IsBoundingPair a b ∧ Disjoint (a ∪ b) ((𝓡∂ 2).boundary S) ∧
        IsPositiveDehnTwist o ∅ a Ta ∧ IsPositiveDehnTwist o ∅ b Tb ∧
        (markedAction hx₀ μ (Ta * Tb⁻¹) = ↑(α * Torelli.bpMap j (j + 1) hj * α⁻¹) ∨
          markedAction hx₀ μ (Ta * Tb⁻¹) = ↑(α * (Torelli.bpMap j (j + 1) hj)⁻¹ * α⁻¹)))
    {W : List (List ℕ)} (hW : [] ∈ W)
    (hcheck : ∀ k, k = 3 ∨ k = 4 → ∀ (U : Fin 2 ↪o Fin k), Handles.IsNeighbours U →
      ∀ β ∈ WordTable.twistPairs.map WordTable.TablePair.aut,
        ∀ y ∈ Handles.triples k (WordTable.conjugateSet W),
        Handles.ext U β * y * (Handles.ext U β)⁻¹ ∈ Handles.triples k (WordTable.conjugateSet W) ∧
        (Handles.ext U β)⁻¹ * y * Handles.ext U β ∈
          Handles.triples k (WordTable.conjugateSet W)) :
    (∀ (a b : Set S) (Ta Tb : Mod o (∅ : Set S)), IsBoundingPair a b →
      Disjoint (a ∪ b) ((𝓡∂ 2).boundary S) → IsPositiveDehnTwist o ∅ a Ta →
      IsPositiveDehnTwist o ∅ b Tb → Ta * Tb⁻¹ ∈ torelliGroup o) ∧
    (∃ (n : ℕ) (a b : Fin n → Set S) (Ta Tb : Fin n → Mod o (∅ : Set S)),
      (∀ i, IsBoundingPair (a i) (b i) ∧ Disjoint (a i ∪ b i) ((𝓡∂ 2).boundary S) ∧
        IsPositiveDehnTwist o ∅ (a i) (Ta i) ∧ IsPositiveDehnTwist o ∅ (b i) (Tb i)) ∧
      Subgroup.closure (Set.range fun i => Ta i * (Tb i)⁻¹) = torelliGroup o) ∧
    Group.FG (torelliGroup o) := by
  refine ⟨fun a b Ta Tb hab hd ha hb => mul_inv_mem_torelliGroup hS hab hd ha hb, ?_⟩
  have := hS.pathConnectedSpace
  have h1g : 1 < g := by omega
  refine exists_boundingPairMaps_closure_eq_of_marking hx₀ μ (fun φ => honto.le ⟨φ, rfl⟩) hinj
    honto.ge (x := (Torelli.bpMap 0 1 h1g : MulAut (FreeGroup (Fin g ⊕ Fin g)))) ?_
    (fun φ a b Ta Tb hab hd ha hb => exists_boundingPairMap_conj φ hab hd ha hb) ?_
  · obtain ⟨a, b, Ta, Tb, j, hj, α, hab, hd, ha, hb, h⟩ := hbase
    let r : wordStabilizer g := Torelli.rot 0 2 j (by omega)
    have hrot : Torelli.bpMap j (j + 1) hj = r * Torelli.bpMap 0 1 h1g * r⁻¹ :=
      eq_mul_inv_of_mul_eq (Torelli.rot_mul_bpMap hj).symm
    refine ⟨a, b, Ta, Tb, _, hab, hd, ha, hb, (α * r).2, ?_⟩
    rw [hrot] at h
    rcases h with h | h
    · exact Or.inl (h.trans (by push_cast; group))
    · exact Or.inr (h.trans (by push_cast; group))
  · obtain ⟨A, hA, hAx, hAc⟩ := WordTable.exists_finite_bpMap_conjugates hW hcheck hg
      (Torelli.wordStabilizer_le_closure_neighbourExtensions (by omega))
    rw [WordTable.seedPair_aut, Torelli.ext_firstHandles_bpMap hg (by omega : 1 < 3)] at hAx hAc
    exact ⟨A, hA, hAx, hAc.trans (Torelli.closure_conjugates_bpMap_eq hg)⟩

end StableMappingClass
