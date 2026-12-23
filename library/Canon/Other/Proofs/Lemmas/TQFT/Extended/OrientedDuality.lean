import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreInverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreTrivial
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedCells

/-!
# Full dualizability of the positive point

In coherent cell data the two elbows are adjoint on both sides and make the positive point fully
dualizable with a trivialised Serre automorphism.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] (D : CellData M)

namespace CellData

/-- The positive point with the negative one as its dual. -/
def dualData (hD : D.IsCoherent) : DualData D.plus where
  dual := D.minus
  ev := D.ev
  coev := D.coev ≫ braiding D.plus D.minus
  zigzag := ⟨⟨D.cuspPlus.hom, D.cuspPlus.inv, hD.cuspPlus_hom_inv, hD.cuspPlus_inv_hom⟩⟩
  zigzag' := ⟨⟨D.cuspMinus.hom, D.cuspMinus.inv, hD.cuspMinus_hom_inv, hD.cuspMinus_inv_hom⟩⟩

/-- The evaluation is left adjoint to the coevaluation. -/
def evAdjunction (hD : D.IsCoherent) : D.ev ⊣ D.coev where
  unit := D.saddle.inv
  counit := D.cap
  left_triangle := by
    have h := hD.saddleCapEv
    calc _ = (λ_ D.ev).hom ≫ D.elbowCells.saddleCapEv ≫ (ρ_ D.ev).inv := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [h, Category.id_comp]
  right_triangle := by
    have h := hD.saddleCap
    calc _ = (ρ_ D.coev).hom ≫ D.elbowCells.saddleCap ≫ (λ_ D.coev).inv := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [h, Category.id_comp]

/-- When a cup and a saddle cancel, the coevaluation is left adjoint to the evaluation. -/
def coevAdjunctionOfMorse (h₁ : D.elbowCells.cupSaddle = 𝟙 D.coev)
    (h₂ : D.elbowCells.cupSaddleEv = 𝟙 D.ev) : D.coev ⊣ D.ev where
  unit := D.cup
  counit := D.saddle.hom
  left_triangle := by
    calc _ = (λ_ D.coev).hom ≫ D.elbowCells.cupSaddle ≫ (ρ_ D.coev).inv := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [h₁, Category.id_comp]
  right_triangle := by
    calc _ = (ρ_ D.ev).hom ≫ D.elbowCells.cupSaddleEv ≫ (λ_ D.ev).inv := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [h₂, Category.id_comp]

/-- The coevaluation is left adjoint to the evaluation. -/
def coevAdjunction (hD : D.IsCoherent) : D.coev ⊣ D.ev :=
  D.coevAdjunctionOfMorse hD.cupSaddle hD.cupSaddleEv

/-- The dual, evaluation and its right adjoint, for the Serre automorphism. -/
def serreData (hD : D.IsCoherent) : SerreData D.plus where
  toDualData := D.dualData hD
  evRight := D.coev
  adj := D.evAdjunction hD

/-- The positive point is fully dualizable. -/
theorem isFullyDualizableObject {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    {D : CellData M} (hD : D.IsCoherent) : IsFullyDualizableObject D.plus :=
  (D.dualData hD).isFullyDualizableObject_of_adjoints (IsRightAdjoint.mk (D.coevAdjunction hD))
    (IsLeftAdjoint.mk (D.evAdjunction hD))

end CellData

open SymmetricMonoidalPresentation.Free in
/-- The cell data of the universal model. -/
abbrev universalData : CellData presentation.Free :=
  CellData.ofModel (universalModel (P := presentation))

/-- The cell data of the universal model are coherent. -/
theorem isCoherent_universalData : universalData.IsCoherent :=
  CellData.isCoherent_ofModel _

end Canon.Bord2.Oriented
