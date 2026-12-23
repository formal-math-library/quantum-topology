import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureCongr
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureHorizontal

/-!
# Horizontal composition of signature structures respects equivalence
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.SignatureCornerBordism

variable {X Y Z : ClosedOrientedManifold 1} {A A' : SignatureBordism X Y}
  {B B' : SignatureBordism Y Z}

/-- Horizontal composition respects equivalence. -/
theorem hcomp_congr {M M' : SignatureCornerBordism A A'} {N N' : SignatureCornerBordism B B'}
    (hM : IsEquivalent M M') (hN : IsEquivalent N N') :
    IsEquivalent (M.hcomp N) (M'.hcomp N') := by
  obtain ⟨φ, hφ, hb, ht, hi, ho, hn⟩ := hM
  obtain ⟨ψ, hψ, hb', ht', hi', ho', hn'⟩ := hN
  let G := M.bordism.hgluing N.bordism
  let G' := M'.bordism.hgluing N'.bordism
  let F := Manifold.CollarGluing.congr (G := G) (G' := G') ho hi'
  have hl : ∀ w, F (G.inl w) = G'.inl (φ w) := fun _ ↦ rfl
  have hr : ∀ w, F (G.inr w) = G'.inr (ψ w) := fun _ ↦ rfl
  let eF := connectedComponentsEquiv F.toHomeomorph
  let eφ := connectedComponentsEquiv φ.toHomeomorph
  let eψ := connectedComponentsEquiv ψ.toHomeomorph
  refine ⟨F, Manifold.CollarGluing.isOrientationPreserving_congr
      (hc₁ := M.bordism.isOrientationPreserving_outSide)
      (hc₂ := N.bordism.isOrientationReversing_inSide)
      (hc₁' := M'.bordism.isOrientationPreserving_outSide)
      (hc₂' := N'.bordism.isOrientationReversing_inSide) ho hi' hφ hψ,
    (CornerBordism.botFace M.bordism N.bordism).eventually_collar_eq
      (CornerBordism.botFace M'.bordism N'.bordism) (fun _ ↦ rfl) (fun _ ↦ rfl) hb hb',
    (CornerBordism.topFace M.bordism N.bordism).eventually_collar_eq
      (CornerBordism.topFace M'.bordism N'.bordism) (fun _ ↦ rfl) (fun _ ↦ rfl) ht ht',
    fun x ↦ (hi x).mono fun p hp ↦ congrArg G'.inl hp,
    fun y ↦ (ho' y).mono fun p hp ↦ congrArg G'.inr hp, fun p ↦ ?_⟩
  suffices key : ∀ c, (M'.hcomp N').signature (eF c) = (M.hcomp N).signature c from
    key (ConnectedComponents.mk p)
  intro c
  have el : ∀ a, G'.continuous_inl.connectedComponentsMap (eφ a) =
      eF (G.continuous_inl.connectedComponentsMap a) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    exact congrArg ConnectedComponents.mk (hl q).symm
  have er : ∀ b, G'.continuous_inr.connectedComponentsMap (eψ b) =
      eF (G.continuous_inr.connectedComponentsMap b) := fun b ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe b
    exact congrArg ConnectedComponents.mk (hr q).symm
  simp only [hcomp]
  congr 1
  · refine (finsum_mem_eq_of_bijOn eφ (eφ.bijOn fun a ↦ ?_) fun a _ ↦ ?_).symm
    · show G'.continuous_inl.connectedComponentsMap (eφ a) = eF c ↔
        G.continuous_inl.connectedComponentsMap a = c
      rw [el, eF.injective.eq_iff]
    · obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
      exact (hn q).symm
  · refine (finsum_mem_eq_of_bijOn eψ (eψ.bijOn fun b ↦ ?_) fun b _ ↦ ?_).symm
    · show G'.continuous_inr.connectedComponentsMap (eψ b) = eF c ↔
        G.continuous_inr.connectedComponentsMap b = c
      rw [er, eF.injective.eq_iff]
    · obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe b
      exact (hn' q).symm

end Canon.SignatureCornerBordism

end
