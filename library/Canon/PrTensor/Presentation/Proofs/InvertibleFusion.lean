/-
Invertible braided fusion categories.
-/
import Canon.BraidedDualizability.BrTensExistence.Proofs
import Canon.PrTensor.Presentation.Proofs.Invertible.Main
import Canon.PrTensor.Presentation.Statements

/-!
# Invertible braided fusion categories: the proof

* `PrTensor.isInvertibleObj_iff_hasTrivialMugerCenter_proved`: the ind-completion of a braided
  fusion category is invertible exactly when its Müger centre is trivial.
-/

namespace PrTensor

open CategoryTheory HigherCat BraidedDualizability

universe u

/-- The ind-completion of a braided fusion category is invertible in `BrTens` exactly when its
Müger centre is trivial.

Route: the source deduces this from its general criterion for invertibility of dualizable objects
and from factorisability and cofactorisability of non-degenerate categories, for which it cites
Shimizu, Farsad, Gainutdinov and Runkel, and its own computation of the Drinfeld map. Here the
equivalence for the cells is
`BraidedDualizability.isInvertibleObject_iff_hasTrivialMugerCenter_proved`: there factorisability is
`Canon.BraidedTensorCatProduct.bijective_map` with
`Canon.BraidedTensorCatProduct.exists_retract_map`, cofactorisability
`Canon.BraidedTensorCatProduct.bijective_crossing`, Morita theory of multifusion categories
`Canon.CenteredBimodule.areEquivalent_of_morita`, and the converse
`Canon.BraidedTensorCat.IsInvertible.isNondegenerate`. Departures: only the fusion case is treated;
the general criterion, the Hopf pairing and the Drinfeld map are not used. It passes to every
presented space by `BraidedDualizability.Invertible.isInvertibleObj_obj_iff`, through
`Invertible.invertible_iff_of_exists_presented`, and existence is
`BraidedDualizability.exists_brTens_proved`. -/
theorem isInvertibleObj_iff_hasTrivialMugerCenter_proved (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (A₀ : Type (u + 1)) [Category.{u} A₀] [Preadditive A₀] [Linear k A₀]
    [MonoidalCategory A₀] [BraidedCategory A₀] [TensorCat.IsFusion k A₀] :
    (∃ (X : BrTensCat k) (I : A₀ ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
        (_ : I.Linear k), IsIndCompletion I) ∧
      (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
        IsSymmetricMonoidalComplete A ∧ Nonempty (BrTensPresentation (⊤ : SubBrTens k) A)) ∧
        ∀ (X : BrTensCat k) (I : A₀ ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k],
          IsIndCompletion I →
          ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4, IsSymmetricMonoidalComplete A →
            ∀ P : BrTensPresentation (⊤ : SubBrTens k) A,
              IsInvertibleObj A (P.obj ⟨X, trivial⟩) ↔ TensorCat.HasTrivialMugerCenter A₀ :=
  Invertible.invertible_iff_of_exists_presented k A₀ (exists_brTens_proved k)

end PrTensor
