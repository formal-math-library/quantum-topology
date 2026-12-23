import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.OnePlane
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositePairing
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingPlaneFaces
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingPlaneRestrict

/-!
# The planes of composites along an object

A composite of central algebras is a plane on `[2] × [0]` and a horizontal composite of centered
bimodule categories is a plane on `[2] × [1]`. Their faces in the first direction are the planes
of the three cells, and the second begins and ends at the planes of the two composites of central
algebras.

## Main definitions

* `BraidedDualizability.BrTensModel.compositePairingPlane`: the triangle of a composite.
* `BraidedDualizability.BrTensModel.hcompositePairingPlane`: the prism of a horizontal composite.

## Main results

* `BraidedDualizability.BrTensModel.compositePairingPlane_faces`: the faces of the triangle.
* `BraidedDualizability.BrTensModel.hcompositePairingPlane_faces`: the faces of the prism.
* `BraidedDualizability.BrTensModel.hcompositePairingPlane_source`,
  `BraidedDualizability.BrTensModel.hcompositePairingPlane_target`: its ends.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}

section One

variable {C : PrTensor.CentralAlg A₁ A₂} {D : PrTensor.CentralAlg A₂ A₃}
  {T : PrTensor.CentralAlg A₁ A₃} (c : PrTensor.CentralAlg.Composite C D T)

/-- The plane on `[2] × [0]` of a composite of central algebras. -/
def compositePairingPlane : Plane k (Fin 3) (Fin 1) :=
  (compositePairing c).toPlane (A₁ := TensorCat.code (tens A₁.toTensCat))
    (A₂ := TensorCat.code (tens A₂.toTensCat)) (A₃ := TensorCat.code (tens A₃.toTensCat))

/-- The faces of the triangle are the planes of the three central algebras. -/
theorem compositePairingPlane_faces :
    (compositePairingPlane c).restrict (SimplexCategory.δ (2 : Fin 3)).toOrderHom OrderHom.id =
        onePlane C ∧
      (compositePairingPlane c).restrict (SimplexCategory.δ (0 : Fin 3)).toOrderHom OrderHom.id =
        onePlane D ∧
      (compositePairingPlane c).restrict (SimplexCategory.δ (1 : Fin 3)).toOrderHom OrderHom.id =
        onePlane T :=
  ⟨(compositePairing c).toPlane_first, (compositePairing c).toPlane_second,
    (compositePairing c).toPlane_composed⟩

end One

section Two

variable {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M : PrTensor.CenteredBimod C₁ D₁}
  {N : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q : PrTensor.CenteredBimod CC DD}
  (h : PrTensor.CenteredBimod.HComposite M N cC cD Q)

/-- The plane on `[2] × [1]` of a horizontal composite. -/
def hcompositePairingPlane : Plane k (Fin 3) (Fin 2) :=
  (hcompositePairing h).toPlane (A₁ := TensorCat.code (tens A₁.toTensCat))
    (A₂ := TensorCat.code (tens A₂.toTensCat)) (A₃ := TensorCat.code (tens A₃.toTensCat))

/-- The faces of the prism are the planes of the three centered bimodule categories. -/
theorem hcompositePairingPlane_faces :
    (hcompositePairingPlane h).restrict (SimplexCategory.δ (2 : Fin 3)).toOrderHom OrderHom.id =
        (centeredCollage M).toPlane (A := TensorCat.code (tens A₁.toTensCat))
          (A' := TensorCat.code (tens A₂.toTensCat)) ∧
      (hcompositePairingPlane h).restrict (SimplexCategory.δ (0 : Fin 3)).toOrderHom OrderHom.id =
        (centeredCollage N).toPlane (A := TensorCat.code (tens A₂.toTensCat))
          (A' := TensorCat.code (tens A₃.toTensCat)) ∧
      (hcompositePairingPlane h).restrict (SimplexCategory.δ (1 : Fin 3)).toOrderHom OrderHom.id =
        (centeredCollage Q).toPlane (A := TensorCat.code (tens A₁.toTensCat))
          (A' := TensorCat.code (tens A₃.toTensCat)) :=
  ⟨(hcompositePairing h).toPlane_first, (hcompositePairing h).toPlane_second,
    (hcompositePairing h).toPlane_composed⟩

/-- The prism begins at the triangle of the composite of the sources. -/
theorem hcompositePairingPlane_source :
    (hcompositePairingPlane h).restrict OrderHom.id
        (SimplexCategory.δ (1 : Fin 2)).toOrderHom = compositePairingPlane cC := by
  rw [SimplexCategory.δ_one_eq_const]
  exact ((hcompositePairing h).toPlane_restrict
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom).symm

/-- The prism ends at the triangle of the composite of the targets. -/
theorem hcompositePairingPlane_target :
    (hcompositePairingPlane h).restrict OrderHom.id
        (SimplexCategory.δ (0 : Fin 2)).toOrderHom = compositePairingPlane cD := by
  rw [SimplexCategory.δ_zero_eq_const]
  exact ((hcompositePairing h).toPlane_restrict
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom).symm

end Two

end BraidedDualizability.BrTensModel

end
