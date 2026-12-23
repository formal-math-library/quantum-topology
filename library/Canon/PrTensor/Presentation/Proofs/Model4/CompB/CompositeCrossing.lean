import Canon.BraidedDualizability.Base.Proofs.CenteredComposite
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.BalancedCrossing
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredCrossing

/-!
# Coded centerings of a composite

The code of the balanced functor of a composite of centered bimodule categories carries the coded
centerings of the two factors to that of the composite: on a value of the functor the centering
of the composite is that of the first, the balancing and that of the second.

## Main results

* `BraidedDualizability.BrTensModel.balancedCrossing_centeredCrossing`: the centerings at a pair
  are carried.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D E : PrTensor.CentralAlg A B}
  {M : PrTensor.CenteredBimod C D} {N : PrTensor.CenteredBimod D E}
  {Q : PrTensor.CenteredBimod C E}

/-- The balanced functor of a composite carries the centerings at a pair. -/
theorem balancedCrossing_centering (c : PrTensor.CenteredBimod.Composite M N Q)
    (p : A.carrier × B.bop.carrier) :
    BalancedCrossing (bimodComposite c.toComposite) (fun m ↦ (M.centering p m).hom)
      (fun n ↦ (N.centering p n).hom) fun q ↦ (Q.centering p q).hom := by
  intro m n
  refine (congrArg (· ≫ μᵣ (c.toComposite.functor.functor.obj m) n (E.functor.obj p).1)
    (c.centering_eq p m n)).trans ?_
  simp only [Category.assoc]
  erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
  rfl

/-- The coded balanced functor of a composite carries the coded centerings at a pair. -/
theorem balancedCrossing_centeredCrossing (c : PrTensor.CenteredBimod.Composite M N Q)
    (p : A.carrier × B.bop.carrier) :
    BalancedCrossing (TensModel.BimoduleBalancedFunctor.coded (M := bimod M.toBimodCatB)
        (N := bimod N.toBimodCatB) (R := bimod Q.toBimodCatB) (bimodComposite c.toComposite))
      (fun n ↦ (centeredCrossing M p n).hom) (fun n ↦ (centeredCrossing N p n).hom)
      fun n ↦ (centeredCrossing Q p n).hom :=
  BalancedCrossing.coded (balancedCrossing_centering c p) _ _ _ (centering_natural Q p)

end BraidedDualizability.BrTensModel

end
