/-
The Drinfeld centre of the category of modules of a connected étale algebra.
-/
import Canon.Lemmas.TensorCat.Condensation.CentreDecomposition
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence
import Canon.TensorCat.Condensation.Statements

/-!
# Proof of the decomposition of the centre of the modules over a connected étale algebra

* `TensorCat.isDeligneProduct_drinfeldCenter_rightMod_proved`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- The Drinfeld centre of the category of right modules over a connected étale algebra of a
non-degenerate braided fusion category is the braided Deligne product of the category and the
reverse of the category of local modules.

Route: Davydov–Müger–Nikshych–Ostrik combine, for Corollary 3.30, Schauenburg's theorem (the
centre of the modules is the category of local modules in the centre) with the local modules in
the product of the category and its reverse.  Neither is used here.  The centre of a fusion
category is fusion and non-degenerate (`DrinfeldCenter.isFusion_of_isFusion_of_charZero`,
`DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`); the central functor is fully faithful
(`ProjMod.central_full`), so that Müger's factorization splits the category off the centre
(`ProjMod.factorization_central`); the centralizer of the image consists of the local modules
(`LocalMod.toCentralizer`).  These are proved for retracts of free modules, whose tensor product
uses the inverse braiding, so they are applied to the reverse braiding and transported by
`RightMod.isTensorEquivalent_projMod` and `LocalMod.isBraidedEquivalent_toRev`; neither the
twist nor the pivotal structure is used.  That the modules form a fusion category, which rests in
the source on the semisimplicity of modules over a separable algebra, is `ProjMod.isFusion` and
`RightMod.isFusion_of_isCondensable`, for the local ones
`LocalMod.isFusion_of_isNondegenerate`. -/
theorem isDeligneProduct_drinfeldCenter_rightMod_proved [IsFusion k C]
    (hC : HasTrivialMugerCenter C) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) :
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    IsFusion k (RightMod A) ∧ IsFusion k (LocalMod A) ∧
      (∃ (_ : Preadditive (DrinfeldCenter (RightMod A)))
        (_ : Linear k (DrinfeldCenter (RightMod A))), DrinfeldCenter.IsInherited k (RightMod A)) ∧
      ∀ [Preadditive (DrinfeldCenter (RightMod A))] [Linear k (DrinfeldCenter (RightMod A))],
        DrinfeldCenter.IsInherited k (RightMod A) →
      ∃ (T : C × LocalMod A ⥤ DrinfeldCenter (RightMod A)) (_ : T.Monoidal),
        IsDeligneProduct k T ∧
          @IsProdBraided C _ _ _ (LocalMod A) _ _ (reverseBraidedCategory (LocalMod A))
            (DrinfeldCenter (RightMod A)) _ _
            (reverseBraidedCategory (DrinfeldCenter (RightMod A))) T _ := by
  have := IsMultitensor.hasCoequalizers k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  refine ⟨RightMod.isFusion_of_isCondensable k A hA,
    LocalMod.isFusion_of_isNondegenerate k hC hA,
    ⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k _⟩, ?_⟩
  intro _ _ hI
  exact exists_centreDecomposition_of_isTensorEquivalent k A hC hA
    (RightMod.isTensorEquivalent_projMod k A hA.2.1) hI

end TensorCat
