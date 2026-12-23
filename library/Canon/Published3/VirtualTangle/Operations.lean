/-
Juxtaposition, capping, rotation and sum of virtual tangle diagrams.
-/
import Canon.Lemmas.Links3.VirtualTangle.ArcEnds
import Canon.Published3.VirtualTangle.Diagram

/-!
# Operations on virtual tangle diagrams

Virtual tangle diagrams are put together by joining their ends.  This file has the operations from
which the calculus of tangles with four ends is made: placing two diagrams side by side, joining
the last two ends of a diagram by an arc outside it and, for diagrams with four ends, the quarter
turn and the sum.

The four ends of a diagram `VirtualTangleDiagram 4` are its corners in counterclockwise order,
`0` at the bottom left, `1` at the bottom right, `2` at the top right and `3` at the top left.

## Main definitions

* `Published3.VirtualTangleDiagram.juxtapose`: two diagrams side by side.
* `Published3.VirtualTangleDiagram.joinLastEnds`: the last two ends joined by an outside arc.
* `Published3.VirtualTangleDiagram.quarterTurn`: the quarter turn of a diagram with four ends.
* `Published3.VirtualTangleDiagram.sum`: the sum of two diagrams with four ends.
-/

namespace Published3

namespace VirtualTangleDiagram

open BarNatan Links

variable {k l : ℕ}

/-- The same diagram with its ends renumbered: the end number `i` gets the number `e i`. -/
def renumber (e : Fin k ≃ Fin l) (D : VirtualTangleDiagram k) : VirtualTangleDiagram l where
  numCrossings := D.numCrossings
  arcs :=
    { pair x := Sum.map e id (D.arcs.pair (Sum.map e.symm id x))
      pair_pair x := by
        rw [Sum.map_map, Equiv.symm_comp_self, Function.comp_id, Sum.map_id_id, id,
          D.arcs.pair_pair, Sum.map_map, Equiv.self_comp_symm, Function.comp_id, Sum.map_id_id, id]
      pair_ne x h := D.arcs.pair_ne (Sum.map e.symm id x) (by
        conv_rhs => rw [← h]
        rw [Sum.map_map, Equiv.symm_comp_self, Function.comp_id, Sum.map_id_id, id])
      loops := D.arcs.loops }
  oddOver := D.oddOver

/-- Two virtual tangle diagrams side by side, as one diagram: no arc joins the two.  The ends of
`D` are numbered before those of `E`, and so are the crossings.

See more: cdm-vassiliev-book p.29
Convention: all ends of a diagram are numbered in one list, and the list of the first diagram comes before that of the second. -/
def juxtapose (D : VirtualTangleDiagram k) (E : VirtualTangleDiagram l) :
    VirtualTangleDiagram (k + l) where
  numCrossings := D.numCrossings + E.numCrossings
  arcs :=
    { pair x := juxtaposeEnd D.numCrossings E.numCrossings k l
        (Sum.map D.arcs.pair E.arcs.pair ((juxtaposeEnd D.numCrossings E.numCrossings k l).symm x))
      pair_pair x := by
        rw [Equiv.symm_apply_apply, ← Equiv.eq_symm_apply]
        rcases (juxtaposeEnd D.numCrossings E.numCrossings k l).symm x with y | y
        · exact congrArg Sum.inl (D.arcs.pair_pair y)
        · exact congrArg Sum.inr (E.arcs.pair_pair y)
      pair_ne x := by
        rw [Ne, ← Equiv.eq_symm_apply]
        rcases (juxtaposeEnd D.numCrossings E.numCrossings k l).symm x with y | y
        · exact fun h => D.arcs.pair_ne y (Sum.inl_injective h)
        · exact fun h => E.arcs.pair_ne y (Sum.inr_injective h)
      loops := D.arcs.loops + E.arcs.loops }
  oddOver := Fin.append D.oddOver E.oddOver

/-- The diagram obtained by joining the last two of the `k + 2` ends of `D` by an arc outside.
The arcs that ended there become one arc; if it was one arc that had both these ends, it becomes a
closed curve without crossings.

See more: bar-natan-dancso-w-knotted-ii p.12
Convention: this is the operation of the wiring diagram with one input whose arcs lead from the first `k` ends of the input to the `k` ends of the output, and join the last two ends of the input. -/
def joinLastEnds (D : VirtualTangleDiagram (k + 2)) : VirtualTangleDiagram k where
  numCrossings := D.numCrossings
  arcs :=
    { pair := Diagram.pull (Diagram.detach D.arcs.pair (Sum.inl (Fin.natAdd k 0))
        (Sum.inl (Fin.natAdd k 1))) (joinIncl D.numCrossings k) (joinProj D.numCrossings k)
      pair_pair := Diagram.pull_pull (Diagram.detach_detach D.arcs.pair_pair _ _)
        (joinProj_joinIncl _ _) (exists_detach_joinIncl D.arcs)
      pair_ne := Diagram.pull_ne (Diagram.detach_ne D.arcs.pair_ne _ _)
        (joinProj_joinIncl _ _) (exists_detach_joinIncl D.arcs)
      loops := D.arcs.loops +
        if D.arcs.pair (Sum.inl (Fin.natAdd k 0)) = Sum.inl (Fin.natAdd k 1) then 1 else 0 }
  oddOver := D.oddOver

/-- The rotation of a virtual tangle diagram with four ends by a quarter turn, counterclockwise:
the corner number `i` is carried to the corner number `i + 1`, the top left one to the bottom left
one.  The inverse is the clockwise quarter turn.

See more: tuzun-sikora-jones-unknot p.4
Convention: the corners are numbered `0` to `3` counterclockwise from the bottom left one. -/
def quarterTurn : VirtualTangleDiagram 4 ≃ VirtualTangleDiagram 4 where
  toFun := renumber (finRotate 4)
  invFun := renumber (finRotate 4).symm
  left_inv D := by
    simp [renumber]
  right_inv D := by
    simp [renumber]

/-- The numbering of the eight ends of two diagrams with four ends that puts the four outer corners
first, counterclockwise from the bottom left one.  Then come the bottom right end of the first
diagram and the bottom left end of the second one, and then the top right end of the first and the
top left end of the second. -/
def sumEnds : Fin (4 + 4) ≃ Fin (4 + 2 + 2) where
  toFun := ![0, 4, 6, 3, 5, 1, 2, 7]
  invFun := ![0, 5, 6, 3, 1, 4, 2, 7]
  left_inv := by decide
  right_inv := by decide

/-- The sum of two virtual tangle diagrams with four ends: `E` is placed to the right of `D`, and
the two right ends of `D` are joined to the two left ends of `E`, the top one to the top one and
the bottom one to the bottom one.

See more: tuzun-sikora-jones-unknot p.3
Convention: the corners are numbered `0` to `3` counterclockwise from the bottom left one; diagrams are added, not isotopy classes, and an arc between the two right ends of `D` and one between the two left ends of `E` close up to a curve without crossings. -/
def sum (D E : VirtualTangleDiagram 4) : VirtualTangleDiagram 4 :=
  ((D.juxtapose E).renumber sumEnds).joinLastEnds.joinLastEnds

end VirtualTangleDiagram

end Published3
