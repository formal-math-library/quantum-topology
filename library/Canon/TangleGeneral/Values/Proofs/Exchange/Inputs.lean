import Canon.CobordismGeneral.Values.Proofs.Reverse.CounitSquare
import Canon.TangleGeneral.Values.Proofs.Exchange.Configurations

/-!
# Counits of the edge plane as inputs of the exchange

The exchange asks for a counit over an edge of the first direction of a solid, on a square of the
fibre over two objects with the paths forgotten.  A counit on a square and triangle of the edge
plane gives one when these are the forgotten images, as for the boxes forced by two mirrored
zigzags.

## Main results

* `TangleGeneral.Values.IsSolid.isCounitSquare_chainForget`: **counits of the edge plane.**
-/

open CategoryTheory Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo
open CobordismGeneral.Exchange (tripleCells chainFibre edgeShape chainForget Objects)
open CobordismGeneral.Values (IsCounitSquare)
open Simplicial

noncomputable section

namespace TangleGeneral.Values

/-- **A counit on the forgotten images in the edge plane is a counit over an edge.** -/
theorem IsSolid.isCounitSquare_chainForget {Z : Local.Diagram 3} (hZ : IsSolid Z)
    {x x' : Objects (tripleCells Z)}
    {T : ((((chainFibre (tripleCells Z)).obj (edgeShape x x')) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {L : levelPoint ((chainFibre (tripleCells Z)).obj (edgeShape x x')) 2}
    {U : ((NUpleSimplicialSpace.cells 1 (edgePlane Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {z : levelPoint (NUpleSimplicialSpace.cells 1 (edgePlane Z)) 2}
    (h : IsCounitSquare hZ.isPlane_edgePlane.isSegalSpace_row
      hZ.isPlane_edgePlane.isSegalSpace_column U z)
    (hbox : DualPart.imageAt (forgetPlane x x') T = U)
    (htop : mapPoint (forgetPlane x x') L = z) :
    IsCounitSquare (hZ.isTripleSegal.row (op ⦋1⦌)) (hZ.isTripleSegal.column (op ⦋1⦌))
      (DualPart.imageAt (chainForget (edgeShape x x')) T)
      (mapPoint (chainForget (edgeShape x x')) L) := by
  subst hbox htop
  have h' := h.map (tripleSlice Z).inv (hZ.isTripleSegal.row (op ⦋1⦌))
    (hZ.isTripleSegal.column (op ⦋1⦌))
  have hU : DualPart.imageAt (tripleSlice Z).inv (DualPart.imageAt (forgetPlane x x') T) =
      DualPart.imageAt (chainForget (edgeShape x x')) T :=
    congrArg (fun s => DualPart.imageAt s (DualPart.imageAt (chainForget (edgeShape x x')) T))
      (tripleSlice Z).hom_inv_id
  have hz : mapPoint (tripleSlice Z).inv (mapPoint (forgetPlane x x') L) =
      mapPoint (chainForget (edgeShape x x')) L :=
    congrArg (fun s => mapPoint s (mapPoint (chainForget (edgeShape x x')) L))
      (tripleSlice Z).hom_inv_id
  exact Eq.mp (congrArg₂ (IsCounitSquare (hZ.isTripleSegal.row (op ⦋1⦌))
    (hZ.isTripleSegal.column (op ⦋1⦌))) hU hz) h'

end TangleGeneral.Values
