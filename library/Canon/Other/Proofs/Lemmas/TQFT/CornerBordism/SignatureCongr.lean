import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorRelationCongr
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureCornerBordism

/-!
# Vertical composition of signature structures respects equivalence

An equivalence of bordisms with corners matches their components and leaves the relation of
interior classes unchanged, so the signatures of a vertical composite depend only on the classes.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- The bijection of components induced by a homeomorphism. -/
def connectedComponentsEquiv {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    (φ : M ≃ₜ M') : ConnectedComponents M ≃ ConnectedComponents M' where
  toFun := φ.continuous.connectedComponentsMap
  invFun := φ.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (φ.symm_apply_apply p)
  right_inv c := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (φ.apply_symm_apply p)

namespace SignatureCornerBordism

variable {X Y : ClosedOrientedManifold 1} {A B C : SignatureBordism X Y}

/-- Vertical composition respects equivalence. -/
theorem vcomp_congr {M M' : SignatureCornerBordism A B} {N N' : SignatureCornerBordism B C}
    (hM : IsEquivalent M M') (hN : IsEquivalent N N') :
    IsEquivalent (M.vcomp N) (M'.vcomp N') := by
  have eM := hM.bordism.interiorRelation_eq
  have eN := hN.bordism.interiorRelation_eq
  obtain ⟨φ, hφ, hb, ht, hi, ho, hn⟩ := hM
  obtain ⟨ψ, hψ, hb', ht', hi', ho', hn'⟩ := hN
  let G := M.bordism.vgluing N.bordism
  let G' := M'.bordism.vgluing N'.bordism
  let F := Manifold.CollarGluing.congr (G := G) (G' := G') ht hb'
  have hl : ∀ w, F (G.inl w) = G'.inl (φ w) := fun _ ↦ rfl
  have hr : ∀ w, F (G.inr w) = G'.inr (ψ w) := fun _ ↦ rfl
  let eF := connectedComponentsEquiv F.toHomeomorph
  let eφ := connectedComponentsEquiv φ.toHomeomorph
  let eψ := connectedComponentsEquiv ψ.toHomeomorph
  have hd : ∀ {T : ClosedOrientedManifold 1}
      {D : Manifold.CollarGluing.FaceData T.doubleGluing G}
      {D' : Manifold.CollarGluing.FaceData T.doubleGluing G'},
      (∀ a, ∀ᶠ p in 𝓝 (a, 0), φ (D.face₁ p) = D'.face₁ p) →
      (∀ a, ∀ᶠ p in 𝓝 (a, 0), ψ (D.face₂ p) = D'.face₂ p) → ∀ a : T.carrier × Icc (0 : ℝ) 1,
        F ∘ (D.collar ∘ Prod.map T.cylinderDouble id) =ᶠ[𝓝 (a, 0)]
          D'.collar ∘ Prod.map T.cylinderDouble id := fun {T D D'} h₁ h₂ a ↦
    ((T.cylinderDouble.continuous.prodMap continuous_id).tendsto' (a, (0 : EuclideanHalfSpace 1))
      (T.cylinderDouble a, 0) rfl).eventually
      (D.eventually_collar_eq D' hl hr h₁ h₂ (T.cylinderDouble a))
  refine ⟨F, Manifold.CollarGluing.isOrientationPreserving_congr
      (hc₁ := M.bordism.isOrientationPreserving_vgluing₁ N.bordism)
      (hc₂ := M.bordism.isOrientationReversing_vgluing₂ N.bordism)
      (hc₁' := M'.bordism.isOrientationPreserving_vgluing₁ N'.bordism)
      (hc₂' := M'.bordism.isOrientationReversing_vgluing₂ N'.bordism) ht hb' hφ hψ,
    fun w ↦ (hb w).mono fun p hp ↦ congrArg G'.inl hp,
    fun w ↦ (ht' w).mono fun p hp ↦ congrArg G'.inr hp,
    hd (D := CornerBordism.inFace _ _) (D' := CornerBordism.inFace _ _) hi hi',
    hd (D := CornerBordism.outFace _ _) (D' := CornerBordism.outFace _ _) ho ho', fun p ↦ ?_⟩
  suffices key : ∀ c, (M'.vcomp N').signature (eF c) = (M.vcomp N).signature c from key
      (ConnectedComponents.mk p)
  intro c
  have el : ∀ a, G'.continuous_inl.connectedComponentsMap (eφ a) =
      eF (G.continuous_inl.connectedComponentsMap a) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    exact congrArg ConnectedComponents.mk (hl q).symm
  have er : ∀ b, G'.continuous_inr.connectedComponentsMap (eψ b) =
      eF (G.continuous_inr.connectedComponentsMap b) := fun b ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe b
    exact congrArg ConnectedComponents.mk (hr q).symm
  have eS : seamClasses M'.bordism N'.bordism (eF c) = seamClasses M.bordism N.bordism c := by
    refine congrArg B.bordism.supportedClasses (Set.ext fun w ↦ ?_)
    have e : M'.bordism.topInclusion w = φ (M.bordism.topInclusion w) :=
      ((ht w).self_of_nhds).symm
    show ConnectedComponents.mk (G'.inl (M'.bordism.topInclusion w)) = eF c ↔
      ConnectedComponents.mk (G.inl (M.bordism.topInclusion w)) = c
    rw [e, ← hl]
    exact eF.injective.eq_iff (a := ConnectedComponents.mk (G.inl (M.bordism.topInclusion w)))
  simp only [vcomp, gluingDefect, eM, eN, eS]
  congr 2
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

end SignatureCornerBordism

end Canon

end
