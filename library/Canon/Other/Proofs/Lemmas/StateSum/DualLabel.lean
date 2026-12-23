import Canon.Other.Proofs.Lemmas.Category.DoubleDual
import Canon.Other.Proofs.Lemmas.StateSum.SimpleFamily

/-!
# Duals of the members of a complete family of simple objects

The dual of a member is isomorphic to a member, which gives an involution of the index set that
preserves dimensions (Lemma 2.11 of Barrett and Westbury applied to duals).
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i} [Fintype ι] [DecidableEq ι]
  {J : ι → C}

omit [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] [Fintype ι] [DecidableEq ι] in
/-- The dual of an object with scalar endomorphisms has scalar endomorphisms. -/
theorem hasScalarEnd_dual (X : C) [HasScalarEnd_o k X] : HasScalarEnd_o k (Xᘁ : C) := by
  have hs : (fun c : k => c • 𝟙 (Xᘁ : C)) = (fun f : X ⟶ X => fᘁ) ∘ fun c : k => c • 𝟙 X := by
    funext c
    simp only [Function.comp_apply]
    rw [← rightAdjointMate_id (X := X)]
    simp [rightAdjointMate]
  refine ⟨hs ▸ Function.Bijective.comp ⟨fun f g h => ?_, fun g => ⟨untranspose g, ?_⟩⟩
    HasScalarEnd_o.bijective_smul_id⟩
  · simpa [untranspose_rightAdjointMate] using congrArg untranspose h
  · exact rightAdjointMate_untranspose g

/-- There is an involution of the index set of a complete family that follows taking duals and
preserves dimensions. -/
theorem IsCompleteSimpleFamily.exists_dual_involution (hJ : IsCompleteSimpleFamily k J) :
    ∃ star : ι → ι, Function.Involutive star ∧
      (∀ a, Nonempty (J (star a) ≅ ((J a)ᘁ : C))) ∧ ∀ a, qdim k (J (star a)) = qdim k (J a) := by
  have h : ∀ a, ∃ b, Nonempty (((J a)ᘁ : C) ≅ J b) := fun a =>
    have := hJ.hasScalarEnd a
    have := hasScalarEnd_dual (k := k) (J a)
    hJ.exists_iso
  choose star hstar using h
  have huniq : ∀ {a b}, (J a ≅ J b) → a = b := fun e =>
    by_contra fun hne => (hJ.not_iso _ _ hne).false e
  refine ⟨star, fun a => huniq ?_, fun a => ⟨(hstar a).some.symm⟩, fun a => ?_⟩
  · exact (hstar (star a)).some.symm ≪≫ rightDualMapIso (hstar a).some ≪≫
      (PivotalCategory.pivotalIso (J a)).symm
  · rw [qdim, qdim, ← catDim_congr (hstar a).some, catDim_rightDual_eq]

/-- The involution can be taken as a permutation that pairs each member with the one it gives. -/
theorem IsCompleteSimpleFamily.exists_dual_equiv (hJ : IsCompleteSimpleFamily k J) :
    ∃ bar : ι ≃ ι, Function.Involutive bar ∧ (∀ a, qdim k (J (bar a)) = qdim k (J a)) ∧
      ∀ a, Nonempty (ExactPairing (J a) (J (bar a))) := by
  obtain ⟨star, hstar, hiso, hq⟩ := hJ.exists_dual_involution
  exact ⟨hstar.toPerm, hstar, hq, fun a => ⟨exactPairingCongrRight (hiso a).some⟩⟩

end Canon
