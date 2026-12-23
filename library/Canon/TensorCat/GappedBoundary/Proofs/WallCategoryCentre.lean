/-
The centre of the wall category of a connected étale algebra.
-/
import Canon.TensorCat.Condensation.Proofs.DrinfeldCentre
import Canon.TensorCat.GappedBoundary.Statements

/-!
# Proof that the centre of the wall category is the product of bulk and reversed local modules

* `TensorCat.wallCategory_drinfeldCenter_isDeligneProduct_proved`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

universe v u

namespace TensorCat

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The Drinfeld centre of the right modules over a connected étale algebra of a non-degenerate
braided fusion category is the braided Deligne product of the category and the reverse of the
category of local modules.

Route: Corollary 3.30 of Davydov, Müger, Nikshych and Ostrik rests on Schauenburg's theorem (the
centre of the modules consists of the local modules in the centre) and on their Lemma 3.29 (the
local modules in the product of the category and its reverse).  Departure: neither is used.  By
`TensorCat.isDeligneProduct_drinfeldCenter_rightMod_proved` the centre of a fusion category is
fusion and non-degenerate (`TensorCat.DrinfeldCenter.isFusion_of_isFusion_of_charZero`,
`TensorCat.DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`), the category embeds fully into it
(`TensorCat.ProjMod.central_full`), so Müger's factorization applies
(`TensorCat.ProjMod.factorization_central`), and the second factor consists of the local modules
(`TensorCat.LocalMod.toCentralizer`).  This is shown for retracts of free modules, with the
reverse braiding, and transported by `TensorCat.RightMod.isTensorEquivalent_projMod`.  That the
right modules form a fusion category rests in the source on the semisimplicity of modules over a
separable algebra, which are summands of free ones; here this is `TensorCat.ProjMod.isFusion`,
carried over to the right modules by `TensorCat.RightMod.isFusion_of_isCondensable`. -/
theorem wallCategory_drinfeldCenter_isDeligneProduct_proved [BraidedCategory C] [IsFusion k C]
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
            (reverseBraidedCategory (DrinfeldCenter (RightMod A))) T _ :=
  isDeligneProduct_drinfeldCenter_rightMod_proved hC A hA

end TensorCat
