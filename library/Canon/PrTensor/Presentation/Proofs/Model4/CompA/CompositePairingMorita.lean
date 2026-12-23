import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositePairingPlane
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositeUniversal
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositeUniversal

/-!
# The planes of composites along an object are Morita

The products in the triangle of a composite of central algebras and in the prism of a horizontal
composite are relative Deligne–Kelly products, so both planes are Morita.

## Main results

* `BraidedDualizability.BrTensModel.isMorita_compositePairingPlane`: the triangle.
* `BraidedDualizability.BrTensModel.isMorita_hcompositePairingPlane`: the prism.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule CentredCollage.cellCocontinuous

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}

/-- The triangle of a composite of central algebras is Morita. -/
theorem isMorita_compositePairingPlane {C : PrTensor.CentralAlg A₁ A₂}
    {D : PrTensor.CentralAlg A₂ A₃} {T : PrTensor.CentralAlg A₁ A₃}
    (c : PrTensor.CentralAlg.Composite C D T) : (compositePairingPlane c).IsMorita :=
  CentredPairing.isMorita_toPlane _ (TensorCat.isMoritaDiagram_collage (tens C.toTensCat))
    (TensorCat.isMoritaDiagram_collage (tens D.toTensCat))
    (TensorCat.isMoritaDiagram_collage (tens T.toTensCat)) fun p q _ ↦ by
      fin_cases p; fin_cases q
      exact isBalancedDeligneKellyProduct_compositePairing c

/-- The prism of a horizontal composite is Morita. -/
theorem isMorita_hcompositePairingPlane {C₁ D₁ : PrTensor.CentralAlg A₁ A₂}
    {C₂ D₂ : PrTensor.CentralAlg A₂ A₃} {CC DD : PrTensor.CentralAlg A₁ A₃}
    {M : PrTensor.CenteredBimod C₁ D₁} {N : PrTensor.CenteredBimod C₂ D₂}
    {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC} {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD}
    {Q : PrTensor.CenteredBimod CC DD} (h : PrTensor.CenteredBimod.HComposite M N cC cD Q) :
    (hcompositePairingPlane h).IsMorita := by
  refine CentredPairing.isMorita_toPlane _
    (TensorCatBimodule.isMoritaDiagram_collage (bimod M.toBimodCatB))
    (TensorCatBimodule.isMoritaDiagram_collage (bimod N.toBimodCatB))
    (TensorCatBimodule.isMoritaDiagram_collage (bimod Q.toBimodCatB)) fun p q g ↦ ?_
  fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
  · exact isBalancedDeligneKellyProduct_compositePairing cC
  · exact isBalancedDeligneKellyProduct_hcompositePairing h
  · exact isBalancedDeligneKellyProduct_compositePairing cD

end BraidedDualizability.BrTensModel

end
