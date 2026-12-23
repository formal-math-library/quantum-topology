import Canon.Diagram.Basic
import Canon.Topology.Knot.Virtual.Link

/-!
# The Gauss diagram of an oriented link diagram

Every crossing of an oriented link diagram is passed twice, once on the upper and once on the lower
strand. The two passages are marked on the circles that parametrise the components and joined by an
arrow, which carries the sign of the crossing. This is the Gauss diagram; read from a starting point
on a single circle, it is the signed Gauss code of a knot diagram.

## Main definition

* `Published3.gaussDiagramOf D o`: the Gauss diagram of the diagram `D` with the orientation `o`.
-/

namespace Published3

open Diagram

variable (D : PD) (o : D.Orientation)

/-- The passages through the crossings, named in two ways: by the dart at which the passage leaves
its crossing, and by the end of the arrow of that crossing that stands for it, which is the tail
`(c, false)` for the upper strand and the head `(c, true)` for the lower one. -/
def passageEquiv : {d : D.Dart // o.out d = true} ≃ D.Crossing × Bool where
  toFun d := (d.1.1, !D.isOver d.1)
  invFun p := ⟨(p.1, if D.isOver (p.1, 0) = p.2 then if o.out (p.1, 1) then 1 else 3
    else if o.out (p.1, 0) then 0 else 2), by
      have h0 : o.out (p.1, 2) = !o.out (p.1, 0) := o.out_opp (p.1, 0)
      have h1 : o.out (p.1, 3) = !o.out (p.1, 1) := o.out_opp (p.1, 1)
      split_ifs <;> simp_all⟩
  left_inv := by
    rintro ⟨⟨c, i⟩, h⟩
    have h0 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
    have h1 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    have h2 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
    have h3 : D.isOver (c, 2) = !D.isOver (c, 1) := D.isOver_rot c 1
    have h4 : D.isOver (c, 3) = !D.isOver (c, 2) := D.isOver_rot c 2
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases key i with rfl | rfl | rfl | rfl <;> simp_all
  right_inv := by
    rintro ⟨c, b⟩
    have h2 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
    have h3 : D.isOver (c, 2) = !D.isOver (c, 1) := D.isOver_rot c 1
    have h4 : D.isOver (c, 3) = !D.isOver (c, 2) := D.isOver_rot c 2
    cases b <;> dsimp only <;> split_ifs <;> simp_all

/-- The Gauss diagram of the link diagram `D` with the orientation `o`. It has an arrow for each
crossing, from the passage of the upper strand to the passage of the lower one, with the local
writhe of the crossing as its sign. The circles are the components: the passage after a given one
is reached along the arc that leaves the crossing. The components without crossings are the circles
without arrow ends.

See more: standard textbooks
Convention: the arrow of a crossing has the number of the crossing; the components are not numbered. -/
def gaussDiagramOf : LinkGaussDiagram where
  m := D.numCrossings
  next := (passageEquiv D o).permCongr <|
    (D.oppPerm * D.edgePerm).subtypePerm fun d => by
      change (o.out (D.opp (D.edge d)) = true) ↔ o.out d = true
      rw [o.out_opp, o.out_edge, Bool.not_not]
  sign c := if D.sign o c = 1 then 1 else -1
  free := D.loops

end Published3
