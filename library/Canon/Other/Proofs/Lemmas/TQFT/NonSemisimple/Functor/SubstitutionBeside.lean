import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Presentation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.BesideVariation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.TubeCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Substitution

/-!
# Two cobordisms that differ in one cube beside an identity

Two decorated cobordisms with adapted collars that vary one another in one cube, where they show
diagrams whose evaluations differ by a scalar, give vectors that differ by it after composition
with any state beside an identity.

## Main results

* `Canon.IsStatePairing.vector_eq_smul_of_showsInCube`, `vector_eq_of_showsInCube`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism
open Skein (ShowsInCube IsPositiveEmbedding SpacePicture closedBox)

namespace IsStatePairing

variable {r : ℕ} [r.AtLeastTwo] {Q : StatePairing r}

/-- Cobordisms diffeomorphic to two with adapted collars that vary one another in a cube where
they show diagrams whose evaluations differ by a scalar, one end being projective, act beside
identities as they evaluate. -/
theorem vector_eq_smul_of_showsInCube (hr : ¬ 4 ∣ r) (hQ : IsStatePairing Q)
    {S T B : DecoratedSurface r} {M₀ M₁ K₀ K₁ : DecoratedCobordism S T}
    {ψ : M₁.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier}
    {φ : EuclideanSpace ℝ (Fin 3) → M₀.Carrier}
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d₀ d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P₀ P₁ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hφ : IsPositiveEmbedding M₀.bordism.orientation φ)
    (hvar : M₀.IsVariation M₁ ψ (φ '' closedBox))
    (hshow₀ : ShowsInCube φ M₀.graph d₀ δ x x' P₀)
    (hshow₁ : ShowsInCube (ψ.symm ∘ φ) M₁.graph d₁ δ x x' P₁)
    (hδ : 0 < δ) (hP : ∃ e ∈ s ++ t, Projective e.1)
    {c : ℂ} (hd : d₀.eval id (fun _ _ f ↦ f) = c • d₁.eval id (fun _ _ f ↦ f))
    (hM₀ : M₀.HasAdaptedCollar) (hM₀' : M₀.HasAdaptedInCollar)
    (hM₁ : M₁.HasAdaptedCollar) (hM₁' : M₁.HasAdaptedInCollar)
    (hK₀ : K₀.IsDiffeomorphic M₀) (hK₁ : K₁.IsDiffeomorphic M₁)
    {W : DecoratedCobordism (DecoratedSurface.empty r) (B.disjointUnion S)} {X X'}
    (hX : IsComposite W (B.identityCylinder.disjointSum K₀) X)
    (hX' : IsComposite W (B.identityCylinder.disjointSum K₁) X') :
    universalSpace.vector (Q (B.disjointUnion T)) X =
      c • universalSpace.vector (Q (B.disjointUnion T)) X' := by
  have hI := ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic (r := r) hr
  have hE := ColouredTriple.existsUnique_isExtendedCGPInvariant (r := r) hr
  have hZ := existsUnique_isZValue hE hI
  have hA := fun {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S)
      (N : DecoratedCobordism S T) (L : DecoratedCobordism T U) MN NL K K'
      (h₁ : IsComposite M N MN) (h₂ : IsComposite MN L K) (h₃ : IsComposite N L NL)
      (h₄ : IsComposite M NL K') ↦
    IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄
  have hU := fun {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) K K' (h : IsComposite M N K) (h' : IsComposite M N K') ↦
    h.isDiffeomorphic h'
  have hfam : IsCubeFamily M₀ ![M₀, M₁]
      (Fin.cons (Diffeomorph.refl _ _ _) (Fin.cons ψ finZeroElim)) φ ![d₀, d₁] δ x x' ![P₀, P₁] :=
    ⟨hφ, Fin.forall_fin_two.2 ⟨IsVariation.refl _ _, hvar⟩,
      Fin.forall_fin_two.2 ⟨hshow₀, hshow₁⟩⟩
  choose f hf using fun i ↦ exists_isStateSpaceMap hQ hZ hU hA
    (B.identityCylinder.disjointSum (![M₀, M₁] i))
  have hsum := sum_smul_map_eq_zero (fun X hc _ ↦ X.exists_surgery_isReadBy hc) hE hI hQ
    (hfam.disjointSum_left B.identityCylinder) hδ hP
    (B.hasAdaptedCollar_identityCylinder.disjointSum hM₀)
    (B.hasAdaptedInCollar_identityCylinder.disjointSum hM₀')
    (Fin.forall_fin_two.2 ⟨B.hasAdaptedCollar_identityCylinder.disjointSum hM₀,
      B.hasAdaptedCollar_identityCylinder.disjointSum hM₁⟩)
    (Fin.forall_fin_two.2 ⟨B.hasAdaptedInCollar_identityCylinder.disjointSum hM₀',
      B.hasAdaptedInCollar_identityCylinder.disjointSum hM₁'⟩)
    ![1, -c] (by simp [Fin.sum_univ_two, hd]) hf
  have heq : f 0 = c • f 1 := by
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    linear_combination (norm := module) hsum
  have h₀ := (hf 0 W).2 X (hX.of_isDiffeomorphic (isDiffeomorphic_refl W)
    ((isDiffeomorphic_refl _).disjointSum hK₀) (isDiffeomorphic_refl X))
  have h₁ := (hf 1 W).2 X' (hX'.of_isDiffeomorphic (isDiffeomorphic_refl W)
    ((isDiffeomorphic_refl _).disjointSum hK₁) (isDiffeomorphic_refl X'))
  rw [← h₀, ← h₁, heq, LinearMap.smul_apply]

/-- Cobordisms diffeomorphic to two with adapted collars that vary one another in a cube where
they show diagrams with one evaluation, one end being projective, act alike beside identities. -/
theorem vector_eq_of_showsInCube (hr : ¬ 4 ∣ r) (hQ : IsStatePairing Q)
    {S T B : DecoratedSurface r} {M₀ M₁ K₀ K₁ : DecoratedCobordism S T}
    {ψ : M₁.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier}
    {φ : EuclideanSpace ℝ (Fin 3) → M₀.Carrier}
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d₀ d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P₀ P₁ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hφ : IsPositiveEmbedding M₀.bordism.orientation φ)
    (hvar : M₀.IsVariation M₁ ψ (φ '' closedBox))
    (hshow₀ : ShowsInCube φ M₀.graph d₀ δ x x' P₀)
    (hshow₁ : ShowsInCube (ψ.symm ∘ φ) M₁.graph d₁ δ x x' P₁)
    (hδ : 0 < δ) (hP : ∃ e ∈ s ++ t, Projective e.1)
    (hd : d₀.eval id (fun _ _ f ↦ f) = d₁.eval id (fun _ _ f ↦ f))
    (hM₀ : M₀.HasAdaptedCollar) (hM₀' : M₀.HasAdaptedInCollar)
    (hM₁ : M₁.HasAdaptedCollar) (hM₁' : M₁.HasAdaptedInCollar)
    (hK₀ : K₀.IsDiffeomorphic M₀) (hK₁ : K₁.IsDiffeomorphic M₁)
    {W : DecoratedCobordism (DecoratedSurface.empty r) (B.disjointUnion S)} {X X'}
    (hX : IsComposite W (B.identityCylinder.disjointSum K₀) X)
    (hX' : IsComposite W (B.identityCylinder.disjointSum K₁) X') :
    universalSpace.vector (Q (B.disjointUnion T)) X =
      universalSpace.vector (Q (B.disjointUnion T)) X' :=
  (hQ.vector_eq_smul_of_showsInCube hr hφ hvar hshow₀ hshow₁ hδ hP (c := 1)
    (hd.trans (one_smul ℂ _).symm) hM₀ hM₀' hM₁ hM₁' hK₀ hK₁ hX hX').trans (one_smul ℂ _)

end IsStatePairing

end Canon

end
