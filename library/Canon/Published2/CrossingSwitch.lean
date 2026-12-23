/-
Changing some of the crossings of a plane diagram.
-/
import Canon.Diagram.Plane

/-!
# Crossing changes on a plane diagram

A crossing change exchanges the over- and the undercrossing at one crossing of a diagram and keeps
the curves.  Here it is made at all crossings of a given set at once.

## Main definitions

* `Published2.CrossingSwitch.switch D S`: the diagram `D` with the crossings in `S` changed.
-/

namespace Published2.CrossingSwitch

open Diagram

/-- The diagram obtained from the plane diagram `D` by **changing the crossings** that lie in the
set `S` of points of the plane: the curves stay the same, the overcrossing and the undercrossing are
exchanged at each crossing in `S`, and all other crossings keep theirs.

See more: clay-rolfsen-ordered-groups p.56
See more: cdm-vassiliev-book p.37
Convention: points of `S` that are not crossings play no role. -/
def switch {n : ℕ} (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) : PlaneDiagram n where
  toFun := D.toFun
  contDiff' := D.contDiff'
  periodic' := D.periodic'
  deriv_ne_zero' := D.deriv_ne_zero'
  transversal' := D.transversal'
  no_triple' := D.no_triple'
  IsOver i s := (D i s ∈ S ∧ D.mirror.IsOver i s) ∨ (D i s ∉ S ∧ D.IsOver i s)
  isOver_periodic' i t := by
    rw [D.periodic i t, D.isOver_periodic, D.mirror.isOver_periodic]
  isOver_crossing' i s h := h.elim (fun h => h.2.1) fun h => D.isOver_crossing h.2
  isOver_xor' i j s t h hne := by
    have h1 := D.isOver_xor h hne
    have h2 := D.mirror.isOver_xor h hne
    rw [h, h1, h2]
    tauto

end Published2.CrossingSwitch
