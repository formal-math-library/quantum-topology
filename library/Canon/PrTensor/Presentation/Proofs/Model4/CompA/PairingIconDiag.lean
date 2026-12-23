import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingPlaneHom

/-!
# Invertibility of icons of planes of pairings on degenerate boxes

An icon of morphisms of pairings whose three icons of collages are invertible over every point
gives an icon of planes invertible on all degenerate boxes.

## Main results

* `BraidedDualizability.BrTensModel.CentredPairing.Hom.isIsoDiag_toPlaneHomFunctor`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

attribute [local instance] CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule CentredCollage.cellCocontinuous

variable {A₁ A₂ A₃ : PrCode k}
  [MonoidalCategory A₁.Obj] [BraidedCategory A₁.Obj] [MonoidalPreadditive A₁.Obj]
  [MonoidalLinear k A₁.Obj] [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₂.Obj] [BraidedCategory A₂.Obj] [MonoidalPreadditive A₂.Obj]
  [MonoidalLinear k A₂.Obj] [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₃.Obj] [BraidedCategory A₃.Obj] [MonoidalPreadditive A₃.Obj]
  [MonoidalLinear k A₃.Obj] [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {X X' : CentredCollage k Q A₁.Obj A₂.Obj} {Y Y' : CentredCollage k Q A₂.Obj A₃.Obj}
  {Z Z' : CentredCollage k Q A₁.Obj A₃.Obj}
  {T : CentredPairing X Y Z} {T' : CentredPairing X' Y' Z'}

namespace CentredPairing.Hom

/-- An icon invertible over every point gives an icon of planes invertible on degenerate
boxes. -/
theorem isIsoDiag_toPlaneHomFunctor {F G : Hom T T'} (η : F ⟶ G)
    (h₁ : ∀ p x, IsIso ((η.fst.icon.app p p le_rfl).app x))
    (h₂ : ∀ p x, IsIso ((η.snd.icon.app p p le_rfl).app x))
    (h₃ : ∀ p x, IsIso ((η.target.icon.app p p le_rfl).app x)) :
    PlaneHom.IsIsoDiag (toPlaneHomFunctor.map η) where
  row {p q} g i x := by
    fin_cases i
    · exact inferInstanceAs (IsIso (𝟙 (x : A₁.Obj)))
    · exact inferInstanceAs (IsIso (𝟙 (x : A₂.Obj)))
    · exact inferInstanceAs (IsIso (𝟙 (x : A₃.Obj)))
  col p i j h x := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact inferInstanceAs (IsIso (𝟙 (x : A₁.Obj)))
    · exact h₁ p x
    · exact h₃ p x
    · exact inferInstanceAs (IsIso (𝟙 (x : A₂.Obj)))
    · exact h₂ p x
    · exact inferInstanceAs (IsIso (𝟙 (x : A₃.Obj)))

end CentredPairing.Hom

end BraidedDualizability.BrTensModel

end
