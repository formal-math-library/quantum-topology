/-
Connected sums of oriented abstract link diagrams.
-/
import Canon.Published3.Diagram.AbstractLinkDiagram
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Connected sums of link diagrams

Two oriented diagrams, each with a base point on one of its curves, have a connected sum: both
curves are cut at their base points, and the loose ends are joined so that the directions fit.  The
diagrams are abstract link diagrams, so that the diagrams of virtual links are included; there the
link of the sum depends on the diagrams and on the base points.

## Main definitions

* `Published3.OrientedAbstractLinkDiagram.connectedSum`: the connected sum of two diagrams at given
  base points.
* `Published3.OrientedAbstractLinkDiagram.IsConnectedSum`: a diagram is a connected sum of two
  diagrams at some base points.
-/

namespace Published3

namespace OrientedAbstractLinkDiagram

/-- A **base point** of an oriented diagram: a point of its curves that is no crossing.  It lies on
an arc between crossings, given by the end at which this arc leaves its first crossing, or on a
closed curve without crossings. -/
abbrev BasePoint (X : OrientedAbstractLinkDiagram) : Type :=
  {d : Fin X.numCrossings × ZMod 4 // X.out d = true} ⊕ Fin X.loops

/-- The ends of arcs at `m + n` crossings, as the ends at the first `m` and at the last `n` ones. -/
def splitEnds (m n : ℕ) :
    Fin (m + n) × ZMod 4 ≃ (Fin m × ZMod 4) ⊕ (Fin n × ZMod 4) :=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)

theorem splitEnds_add (m n : ℕ) (c : Fin (m + n)) (i j : ZMod 4) :
    splitEnds m n (c, i + j) =
      Sum.map (fun d => (d.1, d.2 + j)) (fun d => (d.1, d.2 + j)) (splitEnds m n (c, i)) := by
  simp only [splitEnds, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map]
  rcases finSumFinEquiv.symm c with c | c <;> rfl

variable {X Y : OrientedAbstractLinkDiagram}

/-- The exchange of the ends at which the arcs with the two base points leave their crossings.  A
base point on a closed curve without crossings needs no exchange. -/
def exchange : X.BasePoint → Y.BasePoint →
    Equiv.Perm ((Fin X.numCrossings × ZMod 4) ⊕ (Fin Y.numCrossings × ZMod 4))
  | .inl a, .inl b => Equiv.swap (.inl a) (.inr b)
  | _, _ => Equiv.refl _

theorem exchange_exchange (p : X.BasePoint) (q : Y.BasePoint) (d) :
    exchange p q (exchange p q d) = d := by
  rcases p with p | p <;> rcases q with q | q
  · exact Equiv.swap_apply_self _ _ _
  all_goals rfl

theorem elim_out_exchange (p : X.BasePoint) (q : Y.BasePoint) (d) :
    Sum.elim X.out Y.out (exchange p q d) = Sum.elim X.out Y.out d := by
  rcases p with p | p <;> rcases q with q | q
  · rw [exchange, Equiv.swap_apply_def]
    split_ifs with h h'
    · rw [h, Sum.elim_inl, Sum.elim_inr, p.2, q.2]
    · rw [h', Sum.elim_inl, Sum.elim_inr, p.2, q.2]
    · rfl
  all_goals rfl

/-- The **connected sum** of the oriented diagrams `X` and `Y` at the base points `p` and `q`: a
small piece of curve is removed at each of them, and the four loose ends are joined by two arcs that
run from one diagram to the other and respect the directions.

The crossings of `Y` are put behind those of `X`.  If the arc with `p` runs from the end `a` to the
end `a'`, and the arc with `q` from `b` to `b'`, then in the sum there are arcs from `a` to `b'` and
from `b` to `a'` instead.  A closed curve without crossings that is cut open only lengthens the
curve into which it is inserted.

See more: boden-karimi-classical-results-alternating p.16
Convention: the diagrams are abstract link diagrams, which leave out the virtual crossings, and base points count up to a shift along their arcs; diagrams without directions are summed after a choice of directions on the two curves. -/
def connectedSum (X Y : OrientedAbstractLinkDiagram) (p : X.BasePoint) (q : Y.BasePoint) :
    OrientedAbstractLinkDiagram where
  numCrossings := X.numCrossings + Y.numCrossings
  edge d := (splitEnds _ _).symm
    (exchange p q (Sum.map X.edge Y.edge (exchange p q (splitEnds _ _ d))))
  edge_edge d := by
    rw [Equiv.apply_symm_apply, exchange_exchange, Sum.map_map,
      show X.edge ∘ X.edge = id from funext X.edge_edge,
      show Y.edge ∘ Y.edge = id from funext Y.edge_edge, Sum.map_id_id, id, exchange_exchange,
      Equiv.symm_apply_apply]
  edge_ne d h := by
    rw [Equiv.symm_apply_eq, ← (exchange p q).injective.eq_iff, exchange_exchange] at h
    generalize exchange p q (splitEnds _ _ d) = d at h
    rcases d with d | d
    · exact X.edge_ne d (Sum.inl_injective h)
    · exact Y.edge_ne d (Sum.inr_injective h)
  isOver d := Sum.elim X.isOver Y.isOver (splitEnds _ _ d)
  isOver_add_one c i := by
    rw [splitEnds_add]
    rcases splitEnds _ _ (c, i) with d | d
    · exact X.isOver_add_one d.1 d.2
    · exact Y.isOver_add_one d.1 d.2
  loops := if p.isLeft && q.isLeft then X.loops + Y.loops else X.loops + Y.loops - 1
  out d := Sum.elim X.out Y.out (splitEnds _ _ d)
  out_edge d := by
    rw [Equiv.apply_symm_apply, elim_out_exchange, ← elim_out_exchange p q (splitEnds _ _ d)]
    rcases exchange p q (splitEnds _ _ d) with d | d
    · exact X.out_edge d
    · exact Y.out_edge d
  out_add_two c i := by
    rw [splitEnds_add]
    rcases splitEnds _ _ (c, i) with d | d
    · exact X.out_add_two d.1 d.2
    · exact Y.out_add_two d.1 d.2

/-- Two oriented diagrams are the **same up to names**: a renaming `φ` of the crossings and a turn
of the names of the four ends at each crossing `c` by `r c` carry arcs to arcs, over strands to over
strands and directions to directions, and there are equally many closed curves without crossings.
Such a renaming is a homeomorphism of the surfaces that carries one diagram to the other. -/
def IsSame (X Y : OrientedAbstractLinkDiagram) : Prop :=
  X.loops = Y.loops ∧ ∃ (φ : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (r : Fin X.numCrossings → ZMod 4), ∀ d, let f := fun d => (φ d.1, d.2 + r d.1)
      Y.edge (f d) = f (X.edge d) ∧ Y.isOver (f d) = X.isOver d ∧ Y.out (f d) = X.out d

/-- The oriented diagram `Z` **is a connected sum** of the oriented diagrams `X` and `Y`: it is
`X.connectedSum Y p q` for suitable base points `p` and `q`, up to the names of the crossings.

See more: boden-karimi-classical-results-alternating p.16
Convention: the base points are not part of the data, and different ones may give different links. -/
def IsConnectedSum (X Y Z : OrientedAbstractLinkDiagram) : Prop :=
  ∃ p q, IsSame (X.connectedSum Y p q) Z

end OrientedAbstractLinkDiagram

end Published3
