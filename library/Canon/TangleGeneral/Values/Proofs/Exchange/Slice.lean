import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Slice
import Canon.CobordismGeneral.Values.Proofs.Exchange.Cuts
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Lifting
import Canon.TangleGeneral.Values.Proofs.Three

/-!
# The last two of three directions at an edge of the first

An exchange is read in three directions, the first of which may be a delooping direction.  The
fibres over two objects of the first direction map, forgetting the paths, to the cells of the
edge plane, the last two directions, and this plane is complete when those two directions are.

## Main definitions and results

* `TangleGeneral.Values.tripleSlice`: the level over an edge is the cells of the plane.
* `TangleGeneral.Values.forgetPlane`: the fibres over two objects, read in the plane.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange (tripleCells chainFibre edgeShape chainForget Objects)
open CobordismGeneral.Values (consIndex cellIndexFunctor_comp_consIndex)

noncomputable section

namespace TangleGeneral.Values

variable (Z : Local.Diagram 3)

/-- The level over an edge of the first direction is the cells of the plane of the other two. -/
def tripleSlice :
    (tripleCells Z).obj (op ⦋1⦌) ≅ NUpleSimplicialSpace.cells 1 (edgePlane Z) :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft (prodOpEquiv SimplexCategory).inverse
    (Functor.isoWhiskerRight
      (NatIso.op (eqToIso CobordismGeneral.Exchange.cellIndexFunctor_sectR_replace).symm) Z))

variable {Z}

/-- The fibre over two objects, without the paths, read in the plane. -/
def forgetPlane (x y : Objects (tripleCells Z)) :
    (chainFibre (tripleCells Z)).obj (edgeShape x y) ⟶
      NUpleSimplicialSpace.cells 1 (edgePlane Z) :=
  chainForget (edgeShape x y) ≫ (tripleSlice Z).hom

end TangleGeneral.Values
