import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopLabels
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositePairingMorita

/-!
# The cells of composites along an object

In the diagram of strings of Morita grids a composite of central algebras is the object of
its triangle and a horizontal composite of centered bimodule categories that of its prism.

## Main definitions

* `BraidedDualizability.BrTensModel.oneCompCell`: the cell of a composite of central algebras.
* `BraidedDualizability.BrTensModel.twoHCompCell`: the cell of a horizontal composite.

## Main results

* `BraidedDualizability.BrTensModel.oneCompCell_faces`,
  `BraidedDualizability.BrTensModel.twoHCompCell_faces`: their faces.
-/

noncomputable section

open CategoryTheory Simplicial

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}

section One

variable {C : PrTensor.CentralAlg A₁ A₂} {D : PrTensor.CentralAlg A₂ A₃}
  {T : PrTensor.CentralAlg A₁ A₃} (c : PrTensor.CentralAlg.Composite C D T)

/-- The cell of a composite of central algebras. -/
def oneCompCell : (moritaGrids k).cat 1 2 0 0 :=
  planeObj (compositePairingPlane c) (isMorita_compositePairingPlane c)

/-- Its faces are the cells of the three central algebras. -/
theorem oneCompCell_faces :
    ((moritaGrids k).restrP 1 (SimplexCategory.δ 2) 0 0).obj (oneCompCell c) = oneCell C ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 0 0).obj (oneCompCell c) = oneCell D ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 0 0).obj (oneCompCell c) = oneCell T :=
  ⟨restrP_planeObj_eq _ 0 _ _ (compositePairingPlane_faces c).1,
    restrP_planeObj_eq _ 0 _ _ (compositePairingPlane_faces c).2.1,
    restrP_planeObj_eq _ 0 _ _ (compositePairingPlane_faces c).2.2⟩

end One

section Two

variable {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M : PrTensor.CenteredBimod C₁ D₁}
  {N : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q : PrTensor.CenteredBimod CC DD}
  (h : PrTensor.CenteredBimod.HComposite M N cC cD Q)

/-- The cell of a horizontal composite. -/
def twoHCompCell : (moritaGrids k).cat 1 2 1 0 :=
  planeObj (hcompositePairingPlane h) (isMorita_hcompositePairingPlane h)

/-- Its faces are the cells of the three centered bimodule categories and of the two composites
of central algebras. -/
theorem twoHCompCell_faces :
    ((moritaGrids k).restrP 1 (SimplexCategory.δ 2) 1 0).obj (twoHCompCell h) = twoCell M ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 1 0).obj (twoHCompCell h) = twoCell N ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 1 0).obj (twoHCompCell h) = twoCell Q ∧
      ((moritaGrids k).restrQ 1 2 (SimplexCategory.δ 1) 0).obj (twoHCompCell h) =
        oneCompCell cC ∧
      ((moritaGrids k).restrQ 1 2 (SimplexCategory.δ 0) 0).obj (twoHCompCell h) =
        oneCompCell cD :=
  ⟨restrP_planeObj_eq _ 0 _ _ (hcompositePairingPlane_faces h).1,
    restrP_planeObj_eq _ 0 _ _ (hcompositePairingPlane_faces h).2.1,
    restrP_planeObj_eq _ 0 _ _ (hcompositePairingPlane_faces h).2.2,
    restrQ_planeObj_eq _ 0 _ _ (hcompositePairingPlane_source h),
    restrQ_planeObj_eq _ 0 _ _ (hcompositePairingPlane_target h)⟩

end Two

end BraidedDualizability.BrTensModel

end
