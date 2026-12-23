import Canon.PrTensor.Presentation.Proofs.Model.CellComposite
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredCode
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredExt
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CompositeCrossing
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CompositeSystem

/-!
# The centred collage of a composite of centered bimodule categories

The collage on `[2]` of a composite along a 1-morphism is centred over the codes of the two
braided tensor categories, the systems being those of the three central algebras at the points
and the coded centerings over the edges. Its faces are the centred collages of the three centered
bimodule categories.

## Main definitions

* `BraidedDualizability.BrTensModel.compositeCollage`: the centred collage of a composite.

## Main results

* `BraidedDualizability.BrTensModel.compositeCollage_first`, `compositeCollage_second`,
  `compositeCollage_composed`: its faces.
* `BraidedDualizability.BrTensModel.isMoritaDiagram_compositeCollage`: it is a diagram of the
  Morita 3-category.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial
open scoped MonoidalLeftAction MonoidalRightAction
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D E : PrTensor.CentralAlg A B}
  {M : PrTensor.CenteredBimod C D} {N : PrTensor.CenteredBimod D E}
  {Q : PrTensor.CenteredBimod C E} (c : PrTensor.CenteredBimod.Composite M N Q)

/-- The coded centerings of the objects of the first category make a system on the edge. -/
theorem isEdgeCrossing_left (M : PrTensor.CenteredBimod C D) :
    IsEdgeCrossing (leftSystem C) (leftSystem D)
      fun a ↦ centeredCrossing M ((brDecode A).obj a, 𝟙_ B.bop.carrier) :=
  ⟨(centeredCollage M).left, rfl, rfl, HEq.rfl⟩

/-- The coded centerings of the objects of the second category make a system on the edge. -/
theorem isEdgeCrossing_right (M : PrTensor.CenteredBimod C D) :
    IsEdgeCrossing (rightSystem C) (rightSystem D)
      fun b ↦ centeredCrossing M (𝟙_ A.carrier, (brDecode B).obj b) :=
  ⟨(centeredCollage M).right, rfl, rfl, HEq.rfl⟩

/-- The balanced functor of a composite is cocontinuous in each variable. -/
theorem isCocontinuousBilinear_bimodComposite :
    IsCocontinuousBilinear k (bimodComposite c.toComposite).toFunctor :=
  (isBalancedDeligneKellyProduct_bimodComposite c.toComposite).isCocontinuousBilinear

/-- The centred collage on `[2]` of a composite of centered bimodule categories. -/
def compositeCollage : CentredCollage k (Fin 3) (BrCode A) (BrCode B) where
  collage := TensModel.BimoduleBalancedFunctor.collage (M := bimod M.toBimodCatB)
    (N := bimod N.toBimodCatB) (R := bimod Q.toBimodCatB) (bimodComposite c.toComposite)
    (isCocontinuousBilinear_bimodComposite c)
  left := CentralSystem.composite (leftSystem C) (leftSystem D) (leftSystem E)
    (TensModel.BimoduleBalancedFunctor.coded (M := bimod M.toBimodCatB)
      (N := bimod N.toBimodCatB) (R := bimod Q.toBimodCatB) (bimodComposite c.toComposite))
    (TensModel.BimoduleBalancedFunctor.isCocontinuousBilinear_coded
      (isCocontinuousBilinear_bimodComposite c))
    (isEdgeCrossing_left M) (isEdgeCrossing_left N) (isEdgeCrossing_left Q)
    fun _ ↦ balancedCrossing_centeredCrossing c _
  right := CentralSystem.composite (rightSystem C) (rightSystem D) (rightSystem E)
    (TensModel.BimoduleBalancedFunctor.coded (M := bimod M.toBimodCatB)
      (N := bimod N.toBimodCatB) (R := bimod Q.toBimodCatB) (bimodComposite c.toComposite))
    (TensModel.BimoduleBalancedFunctor.isCocontinuousBilinear_coded
      (isCocontinuousBilinear_bimodComposite c))
    (isEdgeCrossing_right M) (isEdgeCrossing_right N) (isEdgeCrossing_right Q)
    fun _ ↦ balancedCrossing_centeredCrossing c _
  centralize q := by
    fin_cases q
    exacts [(centralCollage C).centralize 0, (centralCollage D).centralize 0,
      (centralCollage E).centralize 0]

/-- The first face of the centred collage of a composite. -/
theorem compositeCollage_first :
    (compositeCollage c).restrict (SimplexCategory.δ (2 : Fin 3)).toOrderHom =
      centeredCollage M := by
  refine CentredCollage.ext_of_heq (TensModel.BimoduleBalancedFunctor.collage_first _
    (isCocontinuousBilinear_bimodComposite c)) ?_ ?_ <;>
  · refine CentralSystem.heq_of_heq (TensModel.BimoduleBalancedFunctor.collage_first _
    (isCocontinuousBilinear_bimodComposite c)) ?_ ?_ ?_ ?_
    · intro q; fin_cases q <;> rfl
    · intro q a a'; fin_cases q <;> rfl
    · intro q; fin_cases q <;> rfl
    · intro p q g a X X' h
      fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide)) <;> cases h <;> rfl

/-- The second face of the centred collage of a composite. -/
theorem compositeCollage_second :
    (compositeCollage c).restrict (SimplexCategory.δ (0 : Fin 3)).toOrderHom =
      centeredCollage N := by
  refine CentredCollage.ext_of_heq (TensModel.BimoduleBalancedFunctor.collage_second _
    (isCocontinuousBilinear_bimodComposite c)) ?_ ?_ <;>
  · refine CentralSystem.heq_of_heq (TensModel.BimoduleBalancedFunctor.collage_second _
    (isCocontinuousBilinear_bimodComposite c)) ?_ ?_ ?_ ?_
    · intro q; fin_cases q <;> rfl
    · intro q a a'; fin_cases q <;> rfl
    · intro q; fin_cases q <;> rfl
    · intro p q g a X X' h
      fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide)) <;> cases h <;> rfl

/-- The composed face of the centred collage of a composite. -/
theorem compositeCollage_composed :
    (compositeCollage c).restrict (SimplexCategory.δ (1 : Fin 3)).toOrderHom =
      centeredCollage Q := by
  refine CentredCollage.ext_of_heq (TensModel.BimoduleBalancedFunctor.collage_composed _
    (isCocontinuousBilinear_bimodComposite c)) ?_ ?_ <;>
  · refine CentralSystem.heq_of_heq (TensModel.BimoduleBalancedFunctor.collage_composed _
    (isCocontinuousBilinear_bimodComposite c)) ?_ ?_ ?_ ?_
    · intro q; fin_cases q <;> rfl
    · intro q a a'; fin_cases q <;> rfl
    · intro q; fin_cases q <;> rfl
    · intro p q g a X X' h
      fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide)) <;> cases h <;> rfl

/-- The collage of a composite is a diagram of the Morita 3-category. -/
theorem isMoritaDiagram_compositeCollage : (compositeCollage c).collage.IsMoritaDiagram :=
  TensModel.BimoduleBalancedFunctor.isMoritaDiagram_collage _
    (isCocontinuousBilinear_bimodComposite c)
    (isBalancedDeligneKellyProduct_bimodComposite c.toComposite)

end BraidedDualizability.BrTensModel

end
