/-
The quarter turn of a tangle diagram with four ends.
-/
import Canon.Diagram.RationalTangle

/-!
# The quarter turn of a tangle diagram

A tangle diagram with four ends, at the corners SW, SE, NE and NW of a square, can be turned by 90
degrees.  Together with the sum of tangles (`Diagram.tangleSum`) this is the operation by which
Conway builds rational and algebraic tangles.

## Main definitions

* `Published2.ConwayTangle.quarterTurn T`: the diagram `T`, turned counterclockwise.
-/

namespace Published2.ConwayTangle

open Diagram TangleB.PD

/-- The corner that follows a corner of the square counterclockwise: SE after SW, NE after SE, NW
after NE, and SW after NW. -/
private def nextCorner : Equiv.Perm (Fin 2 ⊕ Fin 2) where
  toFun := Sum.elim ![endSE, endNE] ![endSW, endNW]
  invFun := Sum.elim ![endNW, endSW] ![endNE, endSE]
  left_inv := by decide
  right_inv := by decide

/-- The ends of strands at the crossings stay, and the four end points move on by one corner. -/
private def turnDart (n : ℕ) : Equiv.Perm ((Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :=
  Equiv.sumCongr (Equiv.refl _) nextCorner

/-- A tangle diagram that is turned by 90 degrees is still drawn in the strip. -/
private theorem isPlanar_turnDart (T : TangleB.PD 2 2) :
    TangleB.PD.IsPlanar fun d =>
      turnDart T.numCrossings (T.edge ((turnDart T.numCrossings).symm d)) := by
  refine (isPlanar_iff_hasFacePotentials (fun d => by simp [T.edge_edge])
    (fun d hd => T.edge_ne _ (by rw [Equiv.eq_symm_apply, hd]))).2
    (((isPlanar_iff_hasFacePotentials T.edge_edge T.edge_ne).1 T.planar).of_equiv
      (turnDart T.numCrossings) (fun d => ?_) fun d => ?_)
  · rcases d with x | p
    · rfl
    · refine congrArg Sum.inr ?_
      revert p
      decide
  · show turnDart T.numCrossings (T.edge ((turnDart T.numCrossings).symm _)) = _
    rw [Equiv.symm_apply_apply]

/-- The **quarter turn** of a tangle diagram with four ends: the picture is turned
counterclockwise by 90 degrees.  The strand that ended at the corner SW ends at SE, the one that
ended at SE ends at NE, the one that ended at NE ends at NW, and the one that ended at NW ends at
SW.  The crossings, the cyclic order of the four ends at each of them, and the strand in front stay
the same.

See more: tuzun-sikora-jones-unknot p.4
Convention: the turn is counterclockwise; three of them make up the clockwise turn. -/
def quarterTurn (T : TangleB.PD 2 2) : TangleB.PD 2 2 where
  numCrossings := T.numCrossings
  edge d := turnDart T.numCrossings (T.edge ((turnDart T.numCrossings).symm d))
  edge_edge d := by simp [T.edge_edge]
  edge_ne d hd := T.edge_ne _ (by rw [Equiv.eq_symm_apply, hd])
  oddOver := T.oddOver
  loops := T.loops
  planar := isPlanar_turnDart T

end Published2.ConwayTangle
