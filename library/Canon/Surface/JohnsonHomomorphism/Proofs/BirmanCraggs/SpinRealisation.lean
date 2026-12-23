/-
Realisation of every quadratic refinement by Birman–Craggs residues, from spin values.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.RealisationNaturality
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinHom

/-!
# Every refinement is realised, from two Seifert forms

Suppose that for each value of the Arf invariant some splitting and embedding of the surface have
their residues in the spin values of a Seifert form whose quadratic function has that invariant.
Then every quadratic refinement of the intersection form gives the residues on separating twists
of genus one for some splitting and embedding.

## Main results

* `StableMappingClass.exists_realisation_of_spinValues`
-/

open scoped Manifold ContDiff
open Set Topology
open Surface (Mod torelliGroup IsBirmanCraggsValue)
open Surface.Johnson (Homology wordStabilizer form)
open StableMappingClass.Johnson (homAction)
open StableMappingClass.Torelli (sepTwist)
open StableMappingClass.TorelliAbelianisation (IsRefinement arfSum)
open StableMappingClass.BirmanCraggs (Idx qval spinValues IsSeifertForm isRefinement_qval
  isBirmanCraggsValue_sepTwist_of_spinValues)

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} [NeZero g] {x₀ : S}

/-- Every refinement is realised on separating twists of genus one, once for each value of the
Arf invariant the residues of one embedding are spin values of a Seifert form of that invariant. -/
theorem exists_realisation_of_spinValues [PathConnectedSpace S] (hg : 3 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hz : ∀ φ : Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g)
    (honto : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range)
    (hgeom : ∀ A : ZMod 2, ∃ Q : Matrix (Idx g) (Idx g) ℤ, IsSeifertForm Q ∧
      arfSum (fun v : Homology g => qval Q ⇑v) = A ∧
      ∃ (g' : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsHeegaardSplitting g' H₁ H₂ ∧ IsEmbedding e ∧ range e ⊆ H₁ ∩ H₂ ∧
        ∀ (φ : torelliGroup o) (c : ZMod 2),
          (markedAction hx₀ μ (φ : Mod o (∅ : Set S)), c) ∈ spinValues Q →
            IsBirmanCraggsValue o H₁ H₂ e φ c)
    (q : Homology g → ZMod 2) (hq : ∀ x y, q (x + y) = q x + q y + (form x y : ZMod 2)) :
    ∃ (g' : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardSplitting g' H₁ H₂ ∧ IsEmbedding e ∧ range e ⊆ H₁ ∩ H₂ ∧
      ∀ (φ : torelliGroup o) (σ : MulAut (FreeGroup (Fin g ⊕ Fin g))), σ ∈ wordStabilizer g →
        markedAction hx₀ μ (φ : Mod o (∅ : Set S)) =
          σ * ↑(sepTwist 0 1 (by omega : 1 ≤ g)) * σ⁻¹ →
        IsBirmanCraggsValue o H₁ H₂ e φ
          (q (homAction g σ (Finsupp.single (.inl ⟨0, by omega⟩) 1)) *
            q (homAction g σ (Finsupp.single (.inr ⟨0, by omega⟩) 1))) := by
  refine exists_realisation_of_arf (by omega) hx₀ μ hz honto (fun A => ?_) q hq
  obtain ⟨Q, hQ, hA, g', H₁, H₂, e, hH, he, hr, hval⟩ := hgeom A
  refine ⟨fun v => qval Q ⇑v, isRefinement_qval hQ, hA, g', H₁, H₂, e, hH, he, hr,
    fun φ σ hσ hφ => ?_⟩
  exact isBirmanCraggsValue_sepTwist_of_spinValues hg hQ hval (isRefinement_qval hQ)
    (fun x => by rw [Finsupp.single_eq_pi_single]) φ σ hσ hφ

end StableMappingClass
