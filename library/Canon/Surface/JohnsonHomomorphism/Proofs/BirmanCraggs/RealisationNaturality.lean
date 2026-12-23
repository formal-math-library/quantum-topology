/-
Birman–Craggs residues of an embedding moved by a diffeomorphism of the surface.
-/
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.RefinementTransitivity
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps
import Canon.Surface.BirmanCraggs
import Canon.Surface.JohnsonHomomorphism.Proofs.TauGlue

/-!
# Moving an embedding by a diffeomorphism

Composing the embedding with a diffeomorphism `h` of the surface turns the residue at a class `φ`
into the residue at `h φ h⁻¹`.  As the stabiliser of the surface word is transitive on quadratic
refinements of one Arf invariant, it is enough to realise one refinement for each value of that
invariant.

## Main results

* `StableMappingClass.isBirmanCraggsValue_comp_iff`
* `StableMappingClass.exists_realisation_of_arf`
-/

open scoped Manifold ContDiff
open Set Topology
open Surface (Mod torelliGroup IsBirmanCraggsValue diffeoGroup)
open Surface.Johnson (Homology wordStabilizer form)
open StableMappingClass.Johnson (homAction)
open StableMappingClass.Torelli (sepTwist)
open StableMappingClass.TorelliAbelianisation (IsRefinement arfSum)

noncomputable section

namespace StableMappingClass

section Naturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The residue of the conjugate by `h` for the embedding `e` is a residue for `e ∘ h`. -/
theorem isBirmanCraggsValue_comp {e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : diffeoGroup o (∅ : Set S)) {φ : Mod o (∅ : Set S)} {c : ZMod 2}
    (hc : IsBirmanCraggsValue o H₁ H₂ e
      (QuotientGroup.mk h * φ * (QuotientGroup.mk h)⁻¹) c) :
    IsBirmanCraggsValue o H₁ H₂ (e ∘ (h : S ≃ₜ S)) φ c := by
  obtain ⟨f, ψ, N, tN, cN, mN, oN, hf, hψ, hid, hreg, hrok⟩ := hc
  refine ⟨h⁻¹ * f * h, ψ, N, tN, cN, mN, oN, ?_, fun y x hy => ?_, fun y hy => hid y ?_, hreg,
    hrok⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hf]
    group
  · rw [hψ y ((h : S ≃ₜ S) x) hy]
    simp [Subgroup.coe_mul]
  · rwa [(h : S ≃ₜ S).surjective.range_comp] at hy

/-- Composing the embedding with a diffeomorphism conjugates the class. -/
theorem isBirmanCraggsValue_comp_iff (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : diffeoGroup o (∅ : Set S)) (φ : Mod o (∅ : Set S)) (c : ZMod 2) :
    IsBirmanCraggsValue o H₁ H₂ (e ∘ (h : S ≃ₜ S)) φ c ↔
      IsBirmanCraggsValue o H₁ H₂ e (QuotientGroup.mk h * φ * (QuotientGroup.mk h)⁻¹) c := by
  refine ⟨fun hc => ?_, isBirmanCraggsValue_comp h⟩
  have hcomp : (e ∘ (h : S ≃ₜ S)) ∘ ((h⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) = e := by
    funext x
    simp
  have h' := isBirmanCraggsValue_comp (e := e ∘ (h : S ≃ₜ S)) h⁻¹
    (φ := QuotientGroup.mk h * φ * (QuotientGroup.mk h)⁻¹) (c := c) (H₁ := H₁) (H₂ := H₂) (by
      convert hc using 1
      rw [QuotientGroup.mk_inv]
      group)
  rwa [hcomp] at h'

end Naturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- If for each value of the Arf invariant one refinement is realised on separating twists of
genus one by a splitting and an embedding, every refinement is. -/
theorem exists_realisation_of_arf [PathConnectedSpace S] (hg : 2 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hz : ∀ φ : Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g)
    (honto : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range)
    (hbase : ∀ A : ZMod 2, ∃ q₀ : Homology g → ZMod 2, IsRefinement q₀ ∧ arfSum q₀ = A ∧
      ∃ (g' : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsHeegaardSplitting g' H₁ H₂ ∧ IsEmbedding e ∧ range e ⊆ H₁ ∩ H₂ ∧
        ∀ (φ : torelliGroup o) (σ : MulAut (FreeGroup (Fin g ⊕ Fin g))), σ ∈ wordStabilizer g →
          markedAction hx₀ μ (φ : Mod o (∅ : Set S)) =
            σ * ↑(sepTwist 0 1 (by omega : 1 ≤ g)) * σ⁻¹ →
          IsBirmanCraggsValue o H₁ H₂ e φ
            (q₀ (homAction g σ (Finsupp.single (.inl ⟨0, by omega⟩) 1)) *
              q₀ (homAction g σ (Finsupp.single (.inr ⟨0, by omega⟩) 1))))
    (q : Homology g → ZMod 2) (hq : IsRefinement q) :
    ∃ (g' : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardSplitting g' H₁ H₂ ∧ IsEmbedding e ∧ range e ⊆ H₁ ∩ H₂ ∧
      ∀ (φ : torelliGroup o) (σ : MulAut (FreeGroup (Fin g ⊕ Fin g))), σ ∈ wordStabilizer g →
        markedAction hx₀ μ (φ : Mod o (∅ : Set S)) =
          σ * ↑(sepTwist 0 1 (by omega : 1 ≤ g)) * σ⁻¹ →
        IsBirmanCraggsValue o H₁ H₂ e φ
          (q (homAction g σ (Finsupp.single (.inl ⟨0, by omega⟩) 1)) *
            q (homAction g σ (Finsupp.single (.inr ⟨0, by omega⟩) 1))) := by
  obtain ⟨q₀, hq₀, hA, g', H₁, H₂, e, hH, he, hr, hval⟩ := hbase (arfSum q)
  obtain ⟨σ₀, hσ₀, hqq⟩ :=
    TorelliAbelianisation.exists_homAction_refinement_eq hg hq₀ hq hA
  obtain ⟨χ, hχ⟩ := honto hσ₀
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective χ
  refine ⟨g', H₁, H₂, e ∘ (h : S ≃ₜ S), hH, he.comp (h : S ≃ₜ S).isEmbedding,
    (range_comp_subset_range _ e).trans hr, fun φ σ hσ hφ => ?_⟩
  rw [isBirmanCraggsValue_comp_iff, hqq, hqq, ← LinearEquiv.mul_apply, ← map_mul,
    ← LinearEquiv.mul_apply, ← map_mul]
  have hmem : QuotientGroup.mk h * (φ : Mod o (∅ : Set S)) * (QuotientGroup.mk h)⁻¹ ∈
      torelliGroup o := by
    refine (Johnson.mem_torelliGroup_iff hx₀ hz _).2 ?_
    rw [map_mul, map_mul, map_inv, hχ]
    exact Johnson.conj_mem_wordTorelli hσ₀ ((Johnson.mem_torelliGroup_iff hx₀ hz _).1 φ.2)
  refine hval ⟨_, hmem⟩ (σ₀ * σ) (mul_mem hσ₀ hσ) ?_
  rw [map_mul, map_mul, map_inv, hχ, hφ]
  group

end StableMappingClass
