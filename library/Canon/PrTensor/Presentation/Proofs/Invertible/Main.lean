import Canon.BraidedDualizability.Invertible.Proofs
import Canon.HigherCat.GammaComplete
import Canon.PrTensor.Presentation.Proofs.Invertible.Cells

/-!
# Invertibility of the ind-completion of a braided fusion category in a presented space

In every space presented as `BrTens` the object of the ind-completion of a braided fusion
category over an algebraically closed field of characteristic zero is invertible exactly when the
Müger centre is trivial; with the existence of a presented space this is the statement
`PrTensor.isInvertibleObj_iff_hasTrivialMugerCenter`.
-/

universe w u

open CategoryTheory HigherCat PrTensor

namespace BraidedDualizability.Invertible

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A₀ : Type (u + 1)}
  [Category.{u} A₀] [Preadditive A₀] [Linear k A₀] [MonoidalCategory A₀] [BraidedCategory A₀]
  [TensorCat.IsFusion k A₀]

/-- In every space presented as `BrTens`, in any universe, the object of the ind-completion of
a braided fusion category is invertible exactly when the Müger centre of that category is
trivial. -/
theorem isInvertibleObj_indCompletion_iff (X : BrTensCat k) (I : A₀ ⥤ X.carrier) [I.Braided]
    [I.Additive] [I.Linear k] (hI : IsIndCompletion I)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4}
    (P : BrTensPresentation (⊤ : SubBrTens k) A) :
    IsInvertibleObj A (P.obj ⟨X, trivial⟩) ↔ TensorCat.HasTrivialMugerCenter A₀ :=
  (isInvertibleObj_obj_iff P ⟨X, trivial⟩).trans
    ((isInvertibleObject_iff_hasTrivialMugerCenter_proved k A₀).2 X I hI)

variable (k) (A₀) in
/-- If some symmetric monoidal complete 4-fold Segal space is presented as `BrTens`, then the
ind-completion of a braided fusion category exists and its object is invertible in every such
space exactly when the Müger centre is trivial. -/
theorem invertible_iff_of_exists_presented
    (hA : ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
      IsSymmetricMonoidalComplete A ∧ Nonempty (BrTensPresentation (⊤ : SubBrTens k) A)) :
    (∃ (X : BrTensCat k) (I : A₀ ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
        (_ : I.Linear k), IsIndCompletion I) ∧
      (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
        IsSymmetricMonoidalComplete A ∧ Nonempty (BrTensPresentation (⊤ : SubBrTens k) A)) ∧
        ∀ (X : BrTensCat k) (I : A₀ ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k],
          IsIndCompletion I →
          ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4, IsSymmetricMonoidalComplete A →
            ∀ P : BrTensPresentation (⊤ : SubBrTens k) A,
              IsInvertibleObj A (P.obj ⟨X, trivial⟩) ↔ TensorCat.HasTrivialMugerCenter A₀ :=
  ⟨(isInvertibleObject_iff_hasTrivialMugerCenter_proved k A₀).1, hA,
    fun X I _ _ _ hI _ _ P => isInvertibleObj_indCompletion_iff X I hI P⟩

end BraidedDualizability.Invertible
