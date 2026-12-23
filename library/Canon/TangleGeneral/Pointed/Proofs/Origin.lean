import Canon.TangleGeneral.Pointed.Proofs.Restriction
import Canon.Tangle.Higher.Evaluation

/-!
# The framed point in a subdiagram of the tangles

A subdiagram of the framed tangles that contains the empty tangles and the framed point receives
the cell of the point, whose boundary goes to the empty tangles.

## Main definitions

* `TangleGeneral.Pointed.pointDesc`: the framed point as a map into a subdiagram.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherTangle

noncomputable section

namespace TangleGeneral.Pointed

open TangleGeneral.Local

variable {k n : ℕ} {S T : Sub (Tang 0 k n)}

/-- The framed point, as a map from the cell to a subdiagram that contains it. -/
abbrev pointDesc (hp : S.Mem (Tang.point 0 k n)) :
    representable (cellIndex (k + n) k) ⟶ S.toDiagram :=
  representable.desc (C := S.toDiagram) ⟨Tang.point 0 k n, hp⟩

/-- The framed point in a subdiagram, followed by the inclusion. -/
theorem pointDesc_ι (hp : S.Mem (Tang.point 0 k n)) :
    pointDesc hp ≫ S.ι = representable.desc (Tang.point 0 k n) :=
  rfl

/-- The framed point restricts on the boundary of the cell to the empty tangles of a subdiagram
that contains both. -/
theorem cellBoundary_pointDesc (hS : ContainsBase S (Tang.empty 0 k n))
    (hp : S.Mem (Tang.point 0 k n)) :
    representableBoundaryι (cellIndex (k + n) k) ≫ pointDesc hp =
      (representableBoundaryι (cellIndex (k + n) k) ≫
        representable.desc (Tang.pointIntervals k n)) ≫ hS.lift :=
  (cancel_mono S.ι).1 (by
    rw [Category.assoc, pointDesc_ι, Category.assoc, Sub.lift_ι]
    exact Tang.cellBoundary_point 0 k n)

end TangleGeneral.Pointed
