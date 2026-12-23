/-
Tangles with some of their components deleted.
-/
import Canon.Tangle.Framed

/-!
# Subtangles

Deleting components of a tangle leaves a tangle with the other components in the same box, as for
the sublinks of a link.

## Main definitions

* `Published2.subtangle T e f`: the tangle with the arcs and the closed components of `T` that the
  injections `e` and `f` pick out.
* `Published2.framedSubtangle T e f`: the same for a framed tangle.
-/

noncomputable section

namespace Published2

variable {a c b m : ℕ}

/-- The **subtangle** of the tangle `T` formed by some of its components, in the box of `T`; the
others are deleted.  It keeps the arcs `e 0, e 1, …` and the closed components `f 0, f 1, …` of `T`.
When `e` is the identity it keeps all arcs and chosen closed components.

See more: moffatt-aarhus-integral-mu p.4
Convention: the components that stay, not the deleted ones, are named, by injections of their numbers, which also number the new tangle. -/
def subtangle (T : TangleB a c) (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c) : TangleB b m where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc i := T.arc (e i)
  circle j := T.circle (f j)
  arc_contDiff i := T.arc_contDiff (e i)
  circle_contDiff j := T.circle_contDiff (f j)
  circle_periodic j := T.circle_periodic (f j)
  arc_deriv_ne_zero i := T.arc_deriv_ne_zero (e i)
  circle_deriv_ne_zero j := T.circle_deriv_ne_zero (f j)
  arc_injective i i' t ht t' ht' h :=
    (T.arc_injective (e i) (e i') t ht t' ht' h).imp_left fun h' => e.injective h'
  circle_injective j j' t ht t' ht' h :=
    (T.circle_injective (f j) (f j') t ht t' ht' h).imp_left fun h' => f.injective h'
  arc_ne_circle i j := T.arc_ne_circle (e i) (f j)
  arc_mem_openBox i := T.arc_mem_openBox (e i)
  circle_mem_openBox j := T.circle_mem_openBox (f j)
  arc_zero_mem i := T.arc_zero_mem (e i)
  arc_one_mem i := T.arc_one_mem (e i)

/-- The **subtangle** of the framed tangle `T` formed by its arcs `e 0, e 1, …` and its closed
components `f 0, f 1, …`, with their framings.

See more: moffatt-aarhus-integral-mu p.4 -/
def framedSubtangle (T : FramedTangleB a c) (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c) :
    FramedTangleB b m where
  toTangleB := subtangle T.toTangleB e f
  arcFrame i := T.arcFrame (e i)
  circleFrame j := T.circleFrame (f j)
  arcFrame_not_tangent i := T.arcFrame_not_tangent (e i)
  arcFrame_zero i := T.arcFrame_zero (e i)
  arcFrame_one i := T.arcFrame_one (e i)
  arcFrame_contDiff i := T.arcFrame_contDiff (e i)
  circleFrame_not_tangent j := T.circleFrame_not_tangent (f j)
  circleFrame_periodic j := T.circleFrame_periodic (f j)
  circleFrame_contDiff j := T.circleFrame_contDiff (f j)

end Published2
