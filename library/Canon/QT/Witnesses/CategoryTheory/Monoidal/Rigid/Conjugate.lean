import Canon.CategoryTheory.Monoidal.Rigid.Conjugate
import Canon.CategoryTheory.Monoidal.Rigid.Conjugate.Sanity


noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Rigid.Conjugate

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.ConjugateSanity _root_.CategoryTheory.ConjugateSanity.ZL

def twoSidedDual_L_one : TwoSidedDual (L 1) where
  obj := L (-1)
  leftPairing :=
    { coevaluation' := cup 1 1
      evaluation' := (cupBar 1 1)†
      coevaluation_evaluation' := (sol1 1).conjugateEquations.1
      evaluation_coevaluation' := dagger_zigzag (sol1 1).conjugateEquations.2 }
  rightPairing :=
    { coevaluation' := cupBar 1 1
      evaluation' := (cup 1 1)†
      coevaluation_evaluation' := (sol1 1).conjugateEquations.2
      evaluation_coevaluation' := dagger_zigzag (sol1 1).conjugateEquations.1 }

theorem isStarCategory_ZL : IsStarCategory ZL where
  dagger_add _ _ := hom_ext (by simp)
  dagger_smul _ _ := hom_ext (by simp)

theorem isNondegeneratePivotal_vecZ2 :
    IsNondegeneratePivotal (SphericalSanity.Tw ℂ (Multiplicative (ZMod 2)) 1) ℂ :=
  isNondegeneratePivotal_tw 1

end QT.Witnesses.CategoryTheory.Monoidal.Rigid.Conjugate
