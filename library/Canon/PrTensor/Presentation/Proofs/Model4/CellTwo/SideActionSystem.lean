import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CentralSystem
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionCommute
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionMul

/-!
# Centred collages from commuting actions

A multiplicative action on a collage with cocontinuous values is a central system, and two
commuting ones, the second multiplicative for the reversed braiding, make the collage centred.

## Main definitions

* `BraidedDualizability.BrTensModel.SideAction.Mul.system`: the central system of an action;
* `BraidedDualizability.BrTensModel.CentredCollage.ofActions`: the centred collage of two
  commuting actions.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B : Collage k Q}

section System

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {S : SideAction B A} {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}

/-- The central system of a multiplicative action: acting on the units and crossing a cell by
acting on it. -/
def SideAction.Mul.system (M : S.Mul br) (hbr : (br (𝟙_ A) (𝟙_ A)).hom = 𝟙 _)
    (hS : ∀ p, IsCocontinuousLinear k (S.at₀ p)) : CentralSystem B A br where
  obj := S.at₀
  cocontinuous := hS
  μ := S.μ
  ε := S.ε
  μ_naturality_left p _ _ f := S.μ_naturality_left p f
  μ_naturality_right p x _ _ f := S.μ_naturality_right p x f
  μ_assoc := S.μ_assoc
  μ_lu := S.μ_lu
  μ_ru := S.μ_ru
  cross g := S.cross g
  cross_naturality_left g _ _ f := S.cross_naturality_left g f
  cross_naturality_right g x _ _ φ := S.cross_naturality_right g x φ
  cross_comp g g' := S.cross_comp g g'
  cross_tensor g := S.cross_tensor g
  cross_braiding p := M.cross_braiding hbr p

end System

section Centred

variable {A A' : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [BraidedCategory A]
  [Preadditive A] [Linear k A] [Category.{u} A'] [MonoidalCategory A'] [BraidedCategory A']
  [Preadditive A'] [Linear k A'] {S : SideAction B A} {T : SideAction B A'}

/-- The braiding of two units is the identity. -/
theorem braiding_unit_unit (C : Type*) [Category C] [MonoidalCategory C] [BraidedCategory C] :
    (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

/-- The centred collage of two commuting multiplicative actions, the second for the reversed
braiding. -/
def CentredCollage.ofActions (M : S.Mul fun a a' ↦ β_ a a')
    (N : T.Mul fun b b' ↦ (β_ b' b).symm) (C : S.Commute T)
    (hS : ∀ p, IsCocontinuousLinear k (S.at₀ p)) (hT : ∀ p, IsCocontinuousLinear k (T.at₀ p)) :
    CentredCollage k Q A A' where
  collage := B
  left := M.system (braiding_unit_unit A) hS
  right := N.system ((Iso.inv_eq_inv (β_ _ _) (Iso.refl _)).2 (braiding_unit_unit A')) hT
  centralize p x z := C.cross_cross p x z

end Centred

end BraidedDualizability.BrTensModel

end
