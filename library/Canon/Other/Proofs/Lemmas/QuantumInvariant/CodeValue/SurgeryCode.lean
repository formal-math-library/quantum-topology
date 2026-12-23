import Canon.Other.Proofs.Braid.Colouring
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The code of surgery on a closed braid

Draw a closed braid in the plane and put a handle at each letter, carrying the strand that is
under there; at the letter the other strand passes through the tunnel of that handle. The surface
so made bounds a handlebody with the meridians of the handles as lower circles. The upper circles
are the components of the closed braid and, for each piece of it from one tunnel to the next, the
circle along both sides of that piece. A component runs with the braid, the circle of a piece up
the left side and down the right side. A meridian has five crossings: the piece that ends at the
tunnel and the one that begins there, and the right side, component and left side of the piece on
the handle.

## Main definitions

* `Canon.BraidSurgery.flow`: the places of the strands, each to the next one.
* `Canon.BraidSurgery.bridges`, `Canon.BraidSurgery.stop`: the handles on a piece and its end.
* `Canon.BraidSurgery.code`: the code.
-/

namespace Canon.BraidSurgery

variable {n m : ℕ} (v : BraidWord (n + 1))

/-- The places of the strands: the letter below which they are, and the position. -/
abbrev Place : Type := Fin v.length × Fin (n + 1)

/-- The exchange of positions at a letter. -/
def exchange (t : Fin v.length) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap (v.get t).1.castSucc (v.get t).1.succ

/-- The next place along the closed braid. -/
def flow : Equiv.Perm (Place v) :=
  ((Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight (exchange v))).trans
    ((Equiv.sigmaEquivProd _ _).trans ((finRotate _).prodCongr (Equiv.refl _)))

/-- The position of the strand that is over at a letter. -/
def overPos (t : Fin v.length) : Fin (n + 1) :=
  bif (v.get t).2 then (v.get t).1.castSucc else (v.get t).1.succ

/-- The position of the strand that is under at a letter. -/
def underPos (t : Fin v.length) : Fin (n + 1) :=
  bif (v.get t).2 then (v.get t).1.succ else (v.get t).1.castSucc

/-- Whether the strand passes through the tunnel at its next letter. -/
def isTunnel (x : Place v) : Bool := decide (x.2 = overPos v x.1)

/-- The handle on which the strand runs at its next letter, if there is one. -/
def bridge? (x : Place v) : Option (Fin v.length) :=
  if x.2 = underPos v x.1 then some x.1 else none

/-- The places after a tunnel, in the order of the strand, until the tunnel is reached again. -/
def afterTunnel (t : Fin v.length) : List (Place v) :=
  ((flow v).toList (t, overPos v t)).tail

/-- The handles on the piece that begins at a tunnel, in its order. -/
def bridges (t : Fin v.length) : List (Fin v.length) :=
  ((afterTunnel v t).takeWhile fun x => !isTunnel v x).filterMap (bridge? v)

/-- The tunnel at which the piece that begins at a tunnel ends. -/
def stop (t : Fin v.length) : Fin v.length :=
  (((afterTunnel v t).find? (isTunnel v)).map Prod.fst).getD t

/-- The colour at a place, when `c` colours the positions at the bottom. -/
def colourAt (c : Fin (n + 1) → Fin m) (x : Place v) : Fin m :=
  BraidWord.topColours c (v.take x.1) x.2

/-- The handles on a component, in its order. -/
def componentBridges (c : Fin (n + 1) → Fin m) (l : Fin m) : List (Fin v.length) :=
  match (List.finRange v.length ×ˢ List.finRange (n + 1)).find? (colourAt v c · == l) with
  | some x => ((flow v).toList x).filterMap (bridge? v)
  | none => []

/-- The five crossings of a meridian. -/
inductive Role
  /-- The piece that ends at the tunnel. -/
  | old
  /-- The piece that begins at the tunnel. -/
  | new
  /-- The right side of the piece on the handle. -/
  | right
  /-- The component on the handle. -/
  | centre
  /-- The left side of the piece on the handle. -/
  | left
  deriving DecidableEq

/-- The number of a role. -/
def Role.index : Role → Fin 5
  | .old => 0
  | .new => 1
  | .right => 2
  | .centre => 3
  | .left => 4

/-- The crossing of a role at a letter. -/
def point (t : Fin v.length) (r : Role) : Fin (v.length * 5) :=
  finProdFinEquiv (t, r.index)

/-- The list of the circle of the piece that begins at a tunnel. -/
def pieceCircle (t : Fin v.length) : List (Fin (v.length * 5)) :=
  (bridges v t).map (point v · .left) ++ point v (stop v t) .old ::
    ((bridges v t).reverse.map (point v · .right) ++ [point v t .new])

/-- The roles along a meridian, with the left coupon of its tunnel on its left. -/
def meridianRoles (over : Bool) : List Role :=
  bif over then [.old, .new, .right, .centre, .left] else [.old, .new, .left, .centre, .right]

/-- Whether the upper circle goes from the right coupon to the left one at a crossing. -/
def isPositiveRole (over : Bool) : Role → Bool
  | .old => false
  | .new => true
  | .right => !over
  | .centre | .left => over

/-- The code of surgery on the closure of a braid word whose bottom colours are the components.
Upper circles: the components, then the pieces by the letters where they begin; lower circles: the
meridians of the letters. -/
def code (c : Fin (n + 1) → Fin m) :
    CrossingCode (m + v.length) v.length (v.length * 5) where
  upper := Fin.append (fun l => (componentBridges v c l).map (point v · .centre)) (pieceCircle v)
  lower t := (meridianRoles (v.get t).2).map (point v t)
  isPositive p :=
    let x := finProdFinEquiv.symm p
    isPositiveRole (v.get x.1).2 (![Role.old, .new, .right, .centre, .left] x.2)

end Canon.BraidSurgery
