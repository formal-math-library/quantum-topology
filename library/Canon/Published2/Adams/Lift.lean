/-
Liftings of a Jacobi diagram on a circle to the connected coverings of the circle.
-/
import Canon.Jacobi.TangleDiagram
import Canon.Lemmas.Links2.ChordCover

/-!
# Liftings to the connected coverings of a circle

The covering `z ↦ z ^ q` of the unit circle has `|q|` sheets. A lifting of a Jacobi diagram on the
circle to this covering gives each leg a sheet; the graph stays as it is, and its legs are met in a
new order on one trip around the covering circle.
-/

namespace Published2.Adams

open Jacobi ChordCabling

/-- The legs of a Jacobi diagram on a circle in the order in which one trip around the circle above
it under `z ↦ z ^ q` meets them, when each leg `a` is lifted to the sheet `s a`. For `q > 0` these
are the legs on the sheet `0` in their order, then those on the sheet `1`, and so on; for `q < 0`
the trip runs the other way. -/
def liftedLegs (D : TangleDiagram Unit) (q : ℤ) (s : D.L → Fin q.natAbs) : List D.L :=
  if q < 0 then (sheetWord ((D.legs ()).map fun a => (a, s a))).reverse
  else sheetWord ((D.legs ()).map fun a => (a, s a))

/-- The legs of a lifting are the legs of the diagram. -/
theorem perm_liftedLegs (D : TangleDiagram Unit) (q : ℤ) (s : D.L → Fin q.natAbs) :
    (liftedLegs D q s).Perm (D.legs ()) := by
  have h : (sheetWord ((D.legs ()).map fun a => (a, s a))).Perm (D.legs ()) := by
    refine (perm_sheetWord _).trans (List.Perm.of_eq ?_)
    rw [List.map_map]
    exact List.map_id _
  unfold liftedLegs
  split_ifs
  · exact (List.reverse_perm _).trans h
  · exact h

/-- The lifting of a Jacobi diagram on a circle to the covering `z ↦ z ^ q` of the circle in which
the leg `a` lies on the sheet `s a`: the same graph, on the covering circle. -/
def lift (D : TangleDiagram Unit) (q : ℤ) (s : D.L → Fin q.natAbs) : TangleDiagram Unit :=
  { D with
    legs := fun _ => liftedLegs D q s
    legs_nodup := fun _ => (perm_liftedLegs D q s).nodup_iff.2 (D.legs_nodup ())
    legs_disjoint := fun _ _ h => (h rfl).elim
    legs_cover := fun a => (D.legs_cover a).imp fun _ h => (perm_liftedLegs D q s).mem_iff.2 h }

end Published2.Adams
