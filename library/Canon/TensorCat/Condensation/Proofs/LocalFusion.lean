import Canon.Lemmas.TensorCat.RightModBridge.Equivalence
import Canon.Lemmas.TensorCat.RightModule.LocalFusion
import Canon.TensorCat.Condensation.Statements

/-!
# Local modules over a connected étale algebra form a braided fusion category

Proof of `TensorCat.isFusion_braided_isLocal_of_isCondensable`.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- The local modules over a connected étale algebra of a braided fusion category form a braided
fusion category inside all right modules.

Route: the right modules form a fusion category, being the retracts of free modules
(`RightMod.isFusion_of_isCondensable`), and the local ones form a fusion subcategory of it
(`RightMod.isFusion_isLocal_fullSubcategory`).  The source gives no proof; the closure properties
and the braiding are proved directly here: closure under tensor products, retracts and direct sums
(`RightMod.isLocal_tensor`, `RightMod.isLocal_retract`, `RightMod.isLocal_biprod`),
under duals by cancelling the pairing (`RightMod.isLocal_of_exactPairing_left`,
`RightMod.isLocal_of_exactPairing_right`), and the descended braiding
(`RightMod.existsUnique_localBraiding`, `RightMod.exists_localBraidedCategory`). -/
theorem isFusion_braided_isLocal_of_isCondensable_proved [IsFusion k C] (A : C) [MonObj A]
    [IsCommMonObj A] (hA : IsCondensable k A) :
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    ∃ _ : (RightMod.isLocal A).IsMonoidal,
      IsFusion k (RightMod.isLocal A).FullSubcategory ∧
      (∀ (M N : RightMod A), Nonempty (ExactPairing M N) ∨ Nonempty (ExactPairing N M) →
        RightMod.isLocal A M → RightMod.isLocal A N) ∧
      (∀ (M N : RightMod A), Nonempty (Retract N M) →
        RightMod.isLocal A M → RightMod.isLocal A N) ∧
      (∀ (M N : RightMod A), RightMod.isLocal A M → RightMod.isLocal A N →
        ∃! e : M ⊗ N ≅ N ⊗ M,
          coequalizer.π (M.act ▷ N.X)
            ((α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act)) ≫ e.hom.1 =
            (β_ M.X N.X).hom ≫ coequalizer.π (N.act ▷ M.X)
            ((α_ N.X A M.X).hom ≫ N.X ◁ ((β_ A M.X).hom ≫ M.act))) ∧
      ∃ b : BraidedCategory (RightMod.isLocal A).FullSubcategory,
        ∀ M N : (RightMod.isLocal A).FullSubcategory,
          coequalizer.π (M.obj.act ▷ N.obj.X)
            ((α_ M.obj.X A N.obj.X).hom ≫ M.obj.X ◁ ((β_ A N.obj.X).hom ≫ N.obj.act)) ≫
              (b.braiding M N).hom.hom.1 =
            (β_ M.obj.X N.obj.X).hom ≫ coequalizer.π (N.obj.act ▷ M.obj.X)
            ((α_ N.obj.X A M.obj.X).hom ≫ N.obj.X ◁ ((β_ A M.obj.X).hom ≫ M.obj.act)) := by
  have := IsMultitensor.hasCoequalizers k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  refine ⟨RightMod.isLocal_isMonoidal, RightMod.isFusion_isLocal_fullSubcategory k, ?_, ?_, ?_,
    RightMod.exists_localBraidedCategory⟩
  · rintro M N (⟨⟨p⟩⟩ | ⟨⟨p⟩⟩) hM
    · exact @RightMod.isLocal_of_exactPairing_right _ _ _ _ _ _ _ _ _ _ M N p hM
    · exact @RightMod.isLocal_of_exactPairing_left _ _ _ _ _ _ _ _ _ _ N M p hM
  · rintro M N ⟨r⟩ hM
    exact RightMod.isLocal_retract r hM
  · intro M N hM hN
    exact RightMod.existsUnique_localBraiding hM hN

end TensorCat
