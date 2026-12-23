/-
Reidemeister moves on the codes of tangle diagrams.
-/
import Canon.Tangle.PlanarDiagram
import Canon.TemperleyLieb.Diagram

/-!
# Reidemeister moves on codes of tangle diagrams

A plane diagram of a tangle is recorded by its code `TangleB.PD`: the crossings with their four
ends of strands in counterclockwise order, the end points on the bottom and top lines, and the arcs
that join all these.  This file defines the Reidemeister moves on such codes.  A move is performed
at a small face of the diagram.  A curl is a face with one side, and the first move removes it.  The
second move removes a face with two sides, along one of which a strand runs on top.  The third move
carries a strand across a face with three sides whose strands lie in three layers.

## Main definitions

* `Published3.TangleCode.IsTriplePointMoveAt`: the third move at a given triangle.
* `Published3.TangleCode.IsOrientedReidemeisterMove`: two oriented diagrams differ by a Reidemeister
  move of a given oriented form.
* `Published3.TangleCode.IsStep`: one step in a chain of moves between oriented diagrams.
-/

namespace Published3

namespace TangleCode

open TangleB

variable {a b : ℕ}

/-- The end of a strand that follows the end `x` counterclockwise at the same crossing. -/
def next {n : ℕ} (x : Fin n × ZMod 4) : Fin n × ZMod 4 := (x.1, x.2 + 1)

/-- What becomes of the ends of arcs of a diagram when its crossing `c` becomes the crossing `f c`
of another diagram and the end `i` there the end `i + r c`: the end points on the two lines stay
where they are. -/
def carry {n m : ℕ} (f : Fin n → Fin m) (r : Fin n → ZMod 4) :
    (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin m × ZMod 4) ⊕ (Fin a ⊕ Fin b) :=
  Sum.map (fun x => (f x.1, x.2 + r x.1)) id

/-- The exchange of the passages at a triangle of `D` with corners `x`, `y`, `z`.  Each of the three
strands along the sides of the triangle passes through two of its crossings.  An end of the strand
at one of them is exchanged with the end of the same strand that points the same way at the
other. -/
def exchange (D : PD a b) (x y z : D.Crossing × ZMod 4) : Equiv.Perm (D.Crossing × ZMod 4) :=
  Equiv.swap (next x) (D.opp y) * Equiv.swap (D.opp (next x)) y *
    Equiv.swap (next y) (D.opp z) * Equiv.swap (D.opp (next y)) z *
    Equiv.swap (next z) (D.opp x) * Equiv.swap (D.opp (next z)) x

/-- The tangle diagram `D'` is the tangle diagram `D` after a third Reidemeister move, the triple
point move, performed at the triangle with corners at the ends `x`, `y`, `z`: the move with its
place and the correspondence of the two diagrams named.

The ends `x`, `y`, `z` lie at three different crossings.  The arc that starts at the end after `x`
stops at `y`, the one that starts at the end after `y` stops at `z`, and the one that starts at the
end after `z` stops at `x`, so that the three arcs bound a face with three sides.  The three strands
along these sides lie in three layers: it is not the case that each of them passes over the next.
The move carries one of the strands across the crossing of the other two.  The crossing `c` of `D`
becomes the crossing `e c` of `D'`, its end `i` the end `i + r c`, and the strand in front stays in
front.  Along each of the three strands the passages through its two crossings are exchanged
(`Published3.TangleCode.exchange`): the end `u` of an arc of `D` becomes the end `Ψ u` of an arc of
`D'`.  The end points of the tangle and the number of closed components without crossings do not
change.

See more: khovanov-functor-valued-tangles p.29
See more: cdm-vassiliev-book p.21
Convention: the source's move is a relation between two diagrams, given by a picture; here its place (the corners of the triangle) and the correspondence of the two diagrams are data, and two codes differ by the move when this holds for some such data. -/
def IsTriplePointMoveAt (D D' : PD a b) (x y z : D.Crossing × ZMod 4)
    (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) (Ψ : D.Dart → D'.Dart) : Prop :=
  x.1 ≠ y.1 ∧ y.1 ≠ z.1 ∧ x.1 ≠ z.1 ∧
    D.edge (.inl (next x)) = .inl y ∧ D.edge (.inl (next y)) = .inl z ∧
    D.edge (.inl (next z)) = .inl x ∧
    ¬ (D.isOver x = D.isOver y ∧ D.isOver y = D.isOver z) ∧
    (∀ u, D'.isOver (e u.1, u.2 + r u.1) = D.isOver u) ∧
    (∀ u, Ψ u = carry e r (Sum.map (exchange D x y z) id u)) ∧
    (∀ u, D'.edge (Ψ u) = Ψ (D.edge u)) ∧ D'.loops = D.loops

instance (D D' : PD a b) (x y z : D.Crossing × ZMod 4) (e : D.Crossing ≃ D'.Crossing)
    (r : D.Crossing → ZMod 4) (Ψ : D.Dart → D'.Dart) :
    Decidable (IsTriplePointMoveAt D D' x y z e r Ψ) := by
  unfold IsTriplePointMoveAt
  infer_instance

/-- A diagram of an oriented tangle with `a` end points on the bottom line and `b` on the top line,
given by its code. -/
abbrev OrientedCode (a b : ℕ) : Type := Σ D : PD a b, D.Orientation

/-- Whether the crossing `c` of an oriented diagram is positive: the direction of the strand behind
is obtained from that of the strand in front by a counterclockwise quarter turn. -/
def isPositive (X : OrientedCode a b) (c : X.1.Crossing) : Bool :=
  (X.2.out (.inl (c, 0)) == X.2.out (.inl (c, 1))) != X.1.oddOver c

/-- The arcs of the diagram `D` and the number of its closed components without crossings, after the
strands through the crossings of the list `cs` have been pulled straight: at each of these crossings
the two ends of either strand are joined, which makes one arc of the two that stopped there, or
closes an arc that stopped at both. -/
def straighten (D : PD a b) (cs : List D.Crossing) : (D.Dart → D.Dart) × ℕ :=
  (cs.flatMap fun c => [(.inl (c, 0), .inl (c, 2)), (.inl (c, 1), .inl (c, 3))]).foldl
    TemperleyLiebB.joinStep (D.edge, D.loops)

/-- The oriented diagram `X` is the oriented diagram `Y` with the crossings of the list `cs` erased
and the strands through them pulled straight.  The crossings of `X` correspond to the remaining
crossings of `Y`, arcs to arcs, the strand in front at a crossing to the strand in front, and the
directions of the strands are kept. -/
def Erases (Y : OrientedCode a b) (cs : List Y.1.Crossing) (X : OrientedCode a b) : Prop :=
  X.1.loops = (straighten Y.1 cs).2 ∧
    ∃ (f : X.1.Crossing → Y.1.Crossing) (r : X.1.Crossing → ZMod 4),
      Function.Injective f ∧ (∀ c, c ∈ cs ↔ ∀ k, f k ≠ c) ∧
      (∀ d, (straighten Y.1 cs).1 (carry f r d) = carry f r (X.1.edge d)) ∧
      (∀ u, Y.1.isOver (f u.1, u.2 + r u.1) = X.1.isOver u) ∧
      ∀ d, Y.2.out (carry f r d) = X.2.out d

/-- The closed components without crossings of the oriented diagram `Y` are among those of the
oriented diagram `X`, each with its direction: for either direction, `Y` has at most as many of them
as `X`. -/
def LoopsAmong (Y X : OrientedCode a b) : Prop :=
  ∀ s : Bool, (Finset.univ.filter fun i => Y.2.loopDir i = s).card ≤
    (Finset.univ.filter fun i => X.2.loopDir i = s).card

/-- The oriented diagram `Y` is the oriented diagram `X` after a Reidemeister move of the oriented
form `τ`, performed so that it adds the curl or the two crossings, or at a triangle of `X`.  The
forms are explained at `Published3.TangleCode.IsOrientedReidemeisterMove`. -/
def IsOrientedMove : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool →
    OrientedCode a b → OrientedCode a b → Prop
  | .inl (ccw, firstOver), X, Y => ∃ x : Y.1.Crossing × ZMod 4,
      Y.1.edge (.inl x) = .inl (next x) ∧ Y.2.out (.inl x) = ccw ∧
        Y.1.isOver (if ccw then x else next x) = firstOver ∧ Erases Y [x.1] X
  | .inr (.inl (parallel, firstPositive)), X, Y => ∃ x y : Y.1.Crossing × ZMod 4,
      x.1 ≠ y.1 ∧ Y.1.edge (.inl (next x)) = .inl y ∧ Y.1.edge (.inl (next y)) = .inl x ∧
        Y.1.isOver x = true ∧ Y.1.isOver y = false ∧
        (Y.2.out (.inl x) != Y.2.out (.inl y)) = parallel ∧
        isPositive Y (if Y.2.out (.inl x) then x.1 else y.1) = firstPositive ∧
        Erases Y [y.1, x.1] X
  | .inr (.inr (tm, tb, mb)), X, Y => ∃ (x y z : X.1.Crossing × ZMod 4)
      (e : X.1.Crossing ≃ Y.1.Crossing) (r : X.1.Crossing → ZMod 4) (Ψ : X.1.Dart → Y.1.Dart),
      IsTriplePointMoveAt X.1 Y.1 x y z e r Ψ ∧ (∀ d, Y.2.out (carry e r d) = X.2.out d) ∧
        X.1.isOver x = true ∧ X.1.isOver z = false ∧
        isPositive X (if X.1.isOver y then x.1 else z.1) = tm ∧
        isPositive X (if X.1.isOver y then z.1 else x.1) = tb ∧ isPositive X y.1 = mb

/-- The oriented tangle diagrams `X` and `Y` differ by a Reidemeister move of the oriented form `τ`.
One of them is the other with a curl added to a strand (first move), with one strand pushed over
another, which adds two crossings (second move), or with a strand carried across the crossing of two
others (third move).  The end points of the tangle, the rest of the diagram and all directions stay
as they are; a closed component without crossings that the removal of a curl or of two crossings
leaves behind may have either direction.

The moves have sixteen oriented forms, since every strand can have either direction.

* `.inl (ccw, firstOver)`, the first move: the loop of the curl is run through counterclockwise iff
  `ccw`, and the strand is in front when it comes to the crossing for the first time iff
  `firstOver`.
* `.inr (.inl (parallel, firstPositive))`, the second move: the two strands run the same way along
  the face between them iff `parallel`, and of the two crossings the one that the strand in front
  meets first is positive iff `firstPositive`.
* `.inr (.inr (tm, tb, mb))`, the third move: the triangle lies between a top, a middle and a bottom
  strand, and the crossing of the top and the middle, of the top and the bottom, and of the middle
  and the bottom strand is positive iff `tm`, `tb`, `mb`.

See more: cdm-vassiliev-book p.21
See more: khovanov-functor-valued-tangles p.28
Convention: the move and its inverse have the same form, which is named by the turning sense, layers and signs at the place of the move; a closed component that the move creates from a curl or two crossings may have either direction, as the code does not tell on which side of it the outside lies. -/
def IsOrientedReidemeisterMove (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)
    (X Y : OrientedCode a b) : Prop :=
  (IsOrientedMove τ X Y ∧ LoopsAmong Y X) ∨ (IsOrientedMove τ Y X ∧ LoopsAmong X Y)

/-- One step in a chain of oriented tangle diagrams that leads from one diagram of a tangle to
another: `X` and `Y` are codes of one diagram, up to an isotopy of plane diagrams, or they differ by
a single Reidemeister move.

See more: khovanov-functor-valued-tangles p.28
Convention: an isotopy of plane diagrams does not change the code, except for the numbering of the crossings and of the four ends at each of them; so the first case says that the codes differ by a renumbering. -/
def IsStep (X Y : OrientedCode a b) : Prop :=
  (Erases X [] Y ∧ LoopsAmong X Y) ∨ ∃ τ, IsOrientedReidemeisterMove τ X Y

end TangleCode

end Published3
