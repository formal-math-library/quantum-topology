import Canon.KnotResurgence.CuspLoop

/-!
# The turning numbers of a loop on the cusps

A loop on the cusps of an ideal triangulation cuts off a corner in every truncation triangle that it
crosses. It turns around this corner to the left or to the right. The signed numbers of the turns
are the coefficients of the completeness equation of the loop.

## Main definition

* `Published2.TurningNumber.turningNumber`: the signed number of turns around a corner.
-/

namespace Published2.TurningNumber

open TuraevViro

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- The **turning number** of a loop on the cusps around a corner of a truncation triangle. The
corner lies in the triangle at the vertex `a` of the tetrahedron `t`, on the edge from `a` to `c`.
The number counts the steps of the loop that cut off this corner, with sign `+1` for an
anticlockwise and `-1` for a clockwise turn around it, as seen from the cusp.

See more: ghrs-1-efficient-triangulations p.18
Convention: for oriented triangulations; as in `TuraevViro.GluedTetrahedra.CuspLoop.holonomy` a turn is anticlockwise if the vertices of its step are in odd order. -/
noncomputable def turningNumber (L : T.CuspLoop) (t : T.Tet) (a c : Fin 4) : ℤ :=
  ∑ i, if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 1 = c
    then -(Equiv.Perm.sign (L.step i).2 : ℤ) else 0

end Published2.TurningNumber
