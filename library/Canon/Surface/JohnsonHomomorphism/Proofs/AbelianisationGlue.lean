/-
The abelianisation of the Torelli group read in a marking.
-/
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.Additivity
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.FreeQuotient
import Canon.Surface.BirmanCraggs
import Canon.Surface.JohnsonHomomorphism.Proofs
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.Residue
import Canon.Surface.JohnsonHomomorphism.Proofs.TauGlue
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The abelianisation, read in a marking

In a marking that makes the mapping class group the stabiliser of the surface word, Johnson's
computation of the abelianised Torelli group follows from two facts about the word Torelli group,
that classes in the kernel of `tau` have order at most two and that they are separated by the
homomorphisms with Birman–Craggs values, and from two facts about those homomorphisms: residues
add, and every quadratic refinement of the form is realised on separating twists.

## Main results

* `StableMappingClass.existsUnique_isBirmanCraggsHom_of_value_mul`
* `StableMappingClass.abelianization_torelliGroup_of_marking`
-/

open scoped Manifold ContDiff
open Set Topology
open Surface (Mod torelliGroup IsJohnsonHomomorphism IsBirmanCraggsHom IsBirmanCraggsValue)
open Surface.Johnson (Homology wordStabilizer form)
open StableMappingClass.Johnson (tau wordTorelli homAction)
open StableMappingClass.Torelli (kernel toKernel sepTwist)

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g g' : ℕ} {x₀ : S}
  {H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- If residues add, each splitting and embedding has exactly one Birman–Craggs homomorphism. -/
theorem existsUnique_isBirmanCraggsHom_of_value_mul (hS : Surface.IsOfType S g 1 0)
    (h : Manifold3.IsHeegaardSplitting g' H₁ H₂) (he : IsEmbedding e) (hr : range e ⊆ H₁ ∩ H₂)
    (hmul : ∀ (φ ψ : torelliGroup o) (c d : ZMod 2),
      IsBirmanCraggsValue o H₁ H₂ e φ c → IsBirmanCraggsValue o H₁ H₂ e ψ d →
        IsBirmanCraggsValue o H₁ H₂ e (φ * ψ : torelliGroup o) (c + d)) :
    ∃! β, IsBirmanCraggsHom o g' H₁ H₂ e β := by
  choose v hv huniq using fun φ =>
    (StableMappingClass.existsUnique_isBirmanCraggsValue o hS h he hr φ)
  let β : torelliGroup o →* Multiplicative (ZMod 2) :=
    MonoidHom.mk' (fun φ => Multiplicative.ofAdd (v φ)) fun φ ψ => by
      rw [← ofAdd_add]
      exact congrArg _ (huniq _ _ (hmul φ ψ _ _ (hv φ) (hv ψ))).symm
  refine ⟨β, ⟨⟨h, he, hr, g, 1, le_rfl, hS⟩,
      fun φ c => ⟨fun hc => (huniq φ c hc).symm, fun hc => ?_⟩⟩,
    fun β' hβ' => ?_⟩
  · rw [← hc]
    exact hv φ
  · refine MonoidHom.ext fun φ => Multiplicative.toAdd.injective ?_
    exact (hβ'.2 φ (v φ)).1 (hv φ)

/-- Johnson's computation of the abelianised Torelli group, from its model in the stabiliser of
the surface word and the properties of the Birman–Craggs residues. -/
theorem abelianization_torelliGroup_of_marking (hS : Surface.IsOfType S g 1 0) (hg : 3 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (c : C(Circle, S)) (hc : c 1 = x₀) (hci : Function.Injective c)
    (hrange : Set.range c = (𝓡∂ 2).boundary S)
    (hμ : μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop c).cast hc.symm hc.symm))) = Surface.surfaceRelator g)
    (hz : ∀ φ : Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g)
    (hinj : Function.Injective (markedAction (o := o) hx₀ μ))
    (honto : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range)
    (hsq : ∀ α : wordTorelli g, tau g α = 1 → Torelli.cls α.2 ^ 2 = 1)
    (hdetect : ∀ α : wordTorelli g, tau g α = 1 →
      (∀ q : Homology g → ZMod 2, (∀ x y, q (x + y) = q x + q y + (form x y : ZMod 2)) →
        ∃ β : kernel g →* Multiplicative (ZMod 2),
          (∀ (σ : MulAut (FreeGroup (Fin g ⊕ Fin g))) (y : kernel g), σ ∈ wordStabilizer g →
            ((y : wordStabilizer g) : MulAut (FreeGroup (Fin g ⊕ Fin g))) =
              σ * ↑(sepTwist 0 1 (by omega : 1 ≤ g)) * σ⁻¹ →
            (β y).toAdd = q (homAction g σ (Finsupp.single (.inl ⟨0, by omega⟩) 1)) *
              q (homAction g σ (Finsupp.single (.inr ⟨0, by omega⟩) 1))) ∧
          β (toKernel α.2) = 1) → Torelli.cls α.2 = 1)
    (hadd : ∀ (g' : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardSplitting g' H₁ H₂ → IsEmbedding e → range e ⊆ H₁ ∩ H₂ →
      ∀ (φ ψ : torelliGroup o) (c d : ZMod 2), IsBirmanCraggsValue o H₁ H₂ e φ c →
        IsBirmanCraggsValue o H₁ H₂ e ψ d →
          IsBirmanCraggsValue o H₁ H₂ e (φ * ψ : torelliGroup o) (c + d))
    (hreal : ∀ q : Homology g → ZMod 2, (∀ x y, q (x + y) = q x + q y + (form x y : ZMod 2)) →
      ∃ (g' : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsHeegaardSplitting g' H₁ H₂ ∧ IsEmbedding e ∧ range e ⊆ H₁ ∩ H₂ ∧
        ∀ (φ : torelliGroup o) (σ : MulAut (FreeGroup (Fin g ⊕ Fin g))), σ ∈ wordStabilizer g →
          markedAction hx₀ μ (φ : Mod o (∅ : Set S)) =
            σ * ↑(sepTwist 0 1 (by omega : 1 ≤ g)) * σ⁻¹ →
          IsBirmanCraggsValue o H₁ H₂ e φ
            (q (homAction g σ (Finsupp.single (.inl ⟨0, by omega⟩) 1)) *
              q (homAction g σ (Finsupp.single (.inr ⟨0, by omega⟩) 1)))) :
    (∃! τ, IsJohnsonHomomorphism o x₀ hx₀ τ) ∧
    (∀ τ, IsJohnsonHomomorphism o x₀ hx₀ τ →
      Function.Surjective (Abelianization.lift τ) ∧
      (Abelianization.lift τ).ker = CommGroup.torsion (Abelianization (torelliGroup o))) ∧
    (∀ t ∈ CommGroup.torsion (Abelianization (torelliGroup o)), t ^ 2 = 1) ∧
    Nonempty (Abelianization (torelliGroup o) ≃*
      Multiplicative (⋀[ℤ]^3 (Johnson.firstHomologyGroup S)) ×
        CommGroup.torsion (Abelianization (torelliGroup o))) ∧
    (∀ (g' : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardSplitting g' H₁ H₂ → IsEmbedding e →
      range e ⊆ H₁ ∩ H₂ → ∃! β, IsBirmanCraggsHom o g' H₁ H₂ e β) ∧
    (∀ t ∈ CommGroup.torsion (Abelianization (torelliGroup o)),
      (∀ (g' : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (β : torelliGroup o →* Multiplicative (ZMod 2)),
        IsBirmanCraggsHom o g' H₁ H₂ e β → Abelianization.lift β t = 1) → t = 1) := by
  have := hS.pathConnectedSpace
  obtain ⟨hex, hsurj⟩ :=
    Surface.existsUnique_isJohnsonHomomorphism_and_surjective_proved o hS hg x₀ hx₀
  let η : torelliGroup o →* kernel g :=
    { toFun := fun φ => toKernel (Johnson.markedTorelli hx₀ hz φ).2
      map_one' := Subtype.ext (Subtype.ext (map_one (markedAction (o := o) hx₀ μ)))
      map_mul' := fun φ ψ => Subtype.ext (Subtype.ext
        (map_mul (markedAction (o := o) hx₀ μ) (φ : Mod o (∅ : Set S)) ψ)) }
  have hη : Function.Bijective η := by
    obtain ⟨hi, hs⟩ := Johnson.markedTorelli_bijective hx₀ hz hinj honto
    refine ⟨fun φ ψ h => hi (Subtype.ext ?_), fun y => ?_⟩
    · exact congrArg (fun z : kernel g =>
        ((z : wordStabilizer g) : MulAut (FreeGroup (Fin g ⊕ Fin g)))) h
    · obtain ⟨φ, hφ⟩ := hs ⟨_, Torelli.mem_kernel_iff.1 y.2⟩
      exact ⟨φ, Subtype.ext (Subtype.ext (congrArg Subtype.val hφ :))⟩
  let E : torelliGroup o ≃* kernel g := MulEquiv.ofBijective η hη
  have hcls : ∀ φ, Abelianization.map η (Abelianization.of φ) =
      Torelli.cls (Johnson.markedTorelli hx₀ hz φ).2 := fun φ => Abelianization.map_of η φ
  have hmapinj : ∀ a, Abelianization.map η a = 1 → a = 1 := fun a ha => by
    refine (E.abelianizationCongr).injective ?_
    rw [map_one, ← ha]
    rfl
  obtain ⟨τ₀, hτ₀, hτu⟩ := hex
  obtain ⟨Ψ, -⟩ := Johnson.exists_linearEquiv_tau hx₀ hS c hc hci hrange hμ hz hτ₀
  have hker : ∀ φ, τ₀ φ = 1 → tau g (Johnson.markedTorelli hx₀ hz φ) = 1 := fun φ h => by
    have h' : φ ∈ τ₀.ker := h
    rw [Johnson.ker_eq_comap_ker_tau hx₀ hS c hc hci hrange hμ hz hτ₀] at h'
    exact h'
  have := Module.Free.of_equiv Ψ
  obtain ⟨hls, hlk, hexp, hsplit⟩ := TorelliAbelianisation.abelianization_over_free τ₀
    (hsurj τ₀ hτ₀) fun φ hφ => hmapinj _ (by rw [map_pow, hcls, hsq _ (hker φ hφ)])
  refine ⟨⟨τ₀, hτ₀, hτu⟩, fun τ hτ => ?_, hexp, hsplit,
    fun g' H₁ H₂ e h he hr =>
      existsUnique_isBirmanCraggsHom_of_value_mul hS h he hr (hadd g' H₁ H₂ e h he hr),
    fun t ht hall => ?_⟩
  · rw [hτu τ hτ]
    exact ⟨hls, hlk⟩
  · rw [← hlk] at ht
    induction t using QuotientGroup.induction_on with
    | H φ =>
      refine hmapinj _ ((hcls φ).trans (hdetect _ (hker φ ht) fun q hq => ?_))
      obtain ⟨g', H₁, H₂, e, h, he, hr, hval⟩ := hreal q hq
      obtain ⟨β, hβ, -⟩ :=
        existsUnique_isBirmanCraggsHom_of_value_mul hS h he hr (hadd g' H₁ H₂ e h he hr)
      refine ⟨β.comp E.symm.toMonoidHom, fun σ y hσ hy => ?_, ?_⟩
      · refine (hβ.2 _ _).1 (hval _ σ hσ ?_)
        obtain ⟨φ', rfl⟩ := E.surjective y
        rw [MulEquiv.coe_toMonoidHom, E.symm_apply_apply]
        exact hy
      · have h' : E.symm (toKernel (Johnson.markedTorelli hx₀ hz φ).2) = φ :=
          E.symm_apply_apply φ
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h']
        exact hall g' H₁ H₂ e β hβ

end StableMappingClass
