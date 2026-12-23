import Canon.Other.Proofs.Knot.Diagram.Basic

/-!
# Oriented and disoriented resolutions

Each crossing of an oriented diagram has one resolution that keeps the orientation and one that
does not. Which of the two a state takes depends on the sign of the crossing.
-/

namespace Canon.ClarkMorrisonWalker

variable (D : LinkDiagram) (B : Finset (Fin D.numCrossings))

/-- The state `B` resolves the crossing in the disoriented way: a positive crossing by its
`1`-smoothing, a negative one by its `0`-smoothing.


-/
def IsDisorientedAt (c : Fin D.numCrossings) : Prop :=
  decide (c ∈ B) = D.isPositive c

instance : DecidablePred (IsDisorientedAt D B) := fun c => decEq (decide (c ∈ B)) (D.isPositive c)

end Canon.ClarkMorrisonWalker
