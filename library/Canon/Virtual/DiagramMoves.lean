/-
The classical, virtual and mixed Reidemeister moves of oriented virtual link diagrams.
-/
import Canon.Diagram.Reidemeister
import Canon.Virtual.OrientedDiagram
import Mathlib.Logic.Relation

/-!
# Moves of virtual link diagrams

A virtual link is a class of virtual link diagrams under isotopy and local moves: the three
Reidemeister moves at classical crossings, their versions at virtual crossings, and the mixed move,
in which a strand with virtual crossings alone slides past a classical crossing.

As for classical diagrams (`Canon.Diagram.Reidemeister`) a move is recognised by a small face: a
curl, a bigon or a triangle.  The kinds of its crossings tell which move it is.  Every move keeps
the directions of the strands, so all orientations of each move occur.

## Main definitions

* `Virtual.OrientedDiagram.IsPlanarIsotopic`: two codes of one picture up to isotopy.
* `Virtual.OrientedDiagram.IsClassicalMove1`, `IsClassicalMove2`, `IsClassicalMove3`: the
  classical moves.
* `Virtual.OrientedDiagram.IsVirtualMove`: the three virtual moves and the mixed move.
* `Virtual.OrientedDiagram.Equivalent`: two diagrams of one virtual link.
* `Virtual.OrientedDiagram.virtualCrossingNumber`: the fewest virtual crossings of such a diagram.
-/

namespace Virtual.OrientedDiagram

/-- The matching `f` of the crossings of `X` with crossings of `Y`, with the rotation `r x` of the
four darts at each crossing `x`, carries classical crossings to classical and virtual to virtual
ones, over strands to over strands at classical crossings, and directions to directions. -/
def CarriesMarks (X Y : OrientedDiagram) (f : X.code.Crossing → Y.code.Crossing)
    (r : X.code.Crossing → ZMod 4) : Prop :=
  (∀ x, Y.isVirtual (f x) = X.isVirtual x) ∧
    (∀ x i, X.isVirtual x = false → Y.code.isOver (f x, i + r x) = X.code.isOver (x, i)) ∧
    ∀ x i, Y.orientation.out (f x, i + r x) = X.orientation.out (x, i)

instance (X Y : OrientedDiagram) (f : X.code.Crossing → Y.code.Crossing)
    (r : X.code.Crossing → ZMod 4) : Decidable (CarriesMarks X Y f r) := by
  unfold CarriesMarks; infer_instance

/-- Two diagrams differ by an isotopy of the sphere only: a bijection `e` of the crossings with
rotations `r` of the labels at each crossing carries arcs to arcs and keeps the kinds of the
crossings, the over strands at classical crossings and the directions, and the numbers of curves
without crossings agree.

See more: dye-kauffman-virtual-crossing-number p.1
Convention: isotopy is that of the sphere, the pieces of a diagram being placed anyhow; over and under are not compared at virtual crossings, nor the directions of curves without crossings, which an isotopy of the sphere reverses. -/
def IsPlanarIsotopic (X Y : OrientedDiagram) : Prop :=
  X.code.loops = Y.code.loops ∧
    ∃ (e : X.code.Crossing ≃ Y.code.Crossing) (r : X.code.Crossing → ZMod 4),
      (∀ x i, Y.code.edge (e x, i + r x) =
        (e (X.code.edge (x, i)).1, (X.code.edge (x, i)).2 + r (X.code.edge (x, i)).1)) ∧
      CarriesMarks X Y e r

instance (X Y : OrientedDiagram) : Decidable (IsPlanarIsotopic X Y) := by
  unfold IsPlanarIsotopic; infer_instance

/-- `X` is `Y` with the crossings of the list `cs` erased, every strand being pulled straight
through them, up to a relabelling that keeps the marks and the directions.  A strand that closes
up becomes a curve without crossings. -/
def Erases (Y : OrientedDiagram) (cs : List Y.code.Crossing) (X : OrientedDiagram) : Prop :=
  X.code.loops = Y.code.loops + Y.code.closedStrands cs ∧
    ∃ (f : X.code.Crossing → Y.code.Crossing) (r : X.code.Crossing → ZMod 4),
      Function.Injective f ∧ (∀ b, b ∈ cs ↔ ∀ x, f x ≠ b) ∧
      (∀ x i, Y.code.straightened cs (f x, i + r x) =
        (f (X.code.edge (x, i)).1, (X.code.edge (x, i)).2 + r (X.code.edge (x, i)).1)) ∧
      CarriesMarks X Y f r

instance (Y : OrientedDiagram) (cs : List Y.code.Crossing) (X : OrientedDiagram) :
    Decidable (Erases Y cs X) := by
  unfold Erases; infer_instance

/-- `Y` is, up to a relabelling that keeps marks and directions, `X` with a strand moved across
the triangle with corners at the darts `a`, `b`, `c`. -/
def FlipsAt (X : OrientedDiagram) (a b c : X.code.Dart) (Y : OrientedDiagram) : Prop :=
  X.code.loops = Y.code.loops ∧
    ∃ (e : X.code.Crossing ≃ Y.code.Crossing) (r : X.code.Crossing → ZMod 4),
      (∀ x i, Y.code.edge (e x, i + r x) =
        (e (X.code.flipEdge a b c (x, i)).1,
          (X.code.flipEdge a b c (x, i)).2 + r (X.code.flipEdge a b c (x, i)).1)) ∧
      CarriesMarks X Y e r

instance (X : OrientedDiagram) (a b c : X.code.Dart) (Y : OrientedDiagram) :
    Decidable (FlipsAt X a b c Y) := by
  unfold FlipsAt; infer_instance

/-- The darts `a`, `b`, `c` are the corners of a face with three sides at three different
crossings. -/
def IsTriangle (X : OrientedDiagram) (a b c : X.code.Dart) : Prop :=
  a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1 ∧
    X.code.edge (X.code.rot a) = b ∧ X.code.edge (X.code.rot b) = c ∧ X.code.edge (X.code.rot c) = a

instance (X : OrientedDiagram) (a b c : X.code.Dart) : Decidable (IsTriangle X a b c) := by
  unfold IsTriangle; infer_instance

/-- The darts `a`, `b` are the corners of a face with two sides at two different crossings. -/
def IsBigon (X : OrientedDiagram) (a b : X.code.Dart) : Prop :=
  a.1 ≠ b.1 ∧ X.code.edge (X.code.rot a) = b ∧ X.code.edge (X.code.rot b) = a

instance (X : OrientedDiagram) (a b : X.code.Dart) : Decidable (IsBigon X a b) := by
  unfold IsBigon; infer_instance

/-- `Y` is `X` with a curl added whose crossing is virtual if `v` is true and classical
otherwise. -/
def AddsCurl (v : Bool) (X Y : OrientedDiagram) : Prop :=
  ∃ d : Y.code.Dart, Y.code.edge d = Y.code.rot d ∧ Y.isVirtual d.1 = v ∧
    Erases Y [d.1] X

instance (v : Bool) (X Y : OrientedDiagram) : Decidable (AddsCurl v X Y) := by
  unfold AddsCurl; infer_instance

/-- `Y` is `X` with one strand pushed over another: the two new crossings are classical and one
strand is over at both. -/
def AddsClassicalBigon (X Y : OrientedDiagram) : Prop :=
  ∃ a b : Y.code.Dart, IsBigon Y a b ∧ Y.isVirtual a.1 = false ∧ Y.isVirtual b.1 = false ∧
    Y.code.isOver a ≠ Y.code.isOver b ∧ Erases Y [a.1, b.1] X

instance (X Y : OrientedDiagram) : Decidable (AddsClassicalBigon X Y) := by
  unfold AddsClassicalBigon; infer_instance

/-- `Y` is `X` with one strand pushed across another by two virtual crossings. -/
def AddsVirtualBigon (X Y : OrientedDiagram) : Prop :=
  ∃ a b : Y.code.Dart, IsBigon Y a b ∧ Y.isVirtual a.1 = true ∧ Y.isVirtual b.1 = true ∧
    Erases Y [a.1, b.1] X

instance (X Y : OrientedDiagram) : Decidable (AddsVirtualBigon X Y) := by
  unfold AddsVirtualBigon; infer_instance

/-- `Y` is `X` with a strand moved across a classical crossing through two classical crossings,
the three strands lying in three layers. -/
def FlipsClassicalTriangle (X Y : OrientedDiagram) : Prop :=
  ∃ a b c : X.code.Dart, IsTriangle X a b c ∧
    X.isVirtual a.1 = false ∧ X.isVirtual b.1 = false ∧ X.isVirtual c.1 = false ∧
    ¬ (X.code.isOver a = X.code.isOver b ∧ X.code.isOver b = X.code.isOver c) ∧
    FlipsAt X a b c Y

instance (X Y : OrientedDiagram) : Decidable (FlipsClassicalTriangle X Y) := by
  unfold FlipsClassicalTriangle; infer_instance

/-- `Y` is `X` with a strand moved across a triangle of three virtual crossings. -/
def FlipsVirtualTriangle (X Y : OrientedDiagram) : Prop :=
  ∃ a b c : X.code.Dart, IsTriangle X a b c ∧
    X.isVirtual a.1 = true ∧ X.isVirtual b.1 = true ∧ X.isVirtual c.1 = true ∧ FlipsAt X a b c Y

instance (X Y : OrientedDiagram) : Decidable (FlipsVirtualTriangle X Y) := by
  unfold FlipsVirtualTriangle; infer_instance

/-- `Y` is `X` with a strand that meets the triangle in two virtual crossings moved across the
classical crossing of the other two strands: the mixed move. -/
def FlipsMixedTriangle (X Y : OrientedDiagram) : Prop :=
  ∃ a b c : X.code.Dart, IsTriangle X a b c ∧
    X.isVirtual a.1 = false ∧ X.isVirtual b.1 = true ∧ X.isVirtual c.1 = true ∧ FlipsAt X a b c Y

instance (X Y : OrientedDiagram) : Decidable (FlipsMixedTriangle X Y) := by
  unfold FlipsMixedTriangle; infer_instance

/-- A classical first Reidemeister move: one diagram is the other with a curl at a classical
crossing, of either sign and on either side of the strand.

See more: dye-kauffman-virtual-crossing-number p.1
Convention: all orientations of a move are moves, and each move may go in either direction. -/
def IsClassicalMove1 (X Y : OrientedDiagram) : Prop :=
  AddsCurl false X Y ∨ AddsCurl false Y X

instance (X Y : OrientedDiagram) : Decidable (IsClassicalMove1 X Y) := by
  unfold IsClassicalMove1; infer_instance

/-- A classical second Reidemeister move: one diagram is the other with one strand pushed over
another, which makes two classical crossings.

See more: dye-kauffman-virtual-crossing-number p.1
Convention: all orientations of a move are moves, and each move may go in either direction. -/
def IsClassicalMove2 (X Y : OrientedDiagram) : Prop :=
  AddsClassicalBigon X Y ∨ AddsClassicalBigon Y X

instance (X Y : OrientedDiagram) : Decidable (IsClassicalMove2 X Y) := by
  unfold IsClassicalMove2; infer_instance

/-- A classical third Reidemeister move: a strand moves across the crossing of two others, the
three crossings being classical and the three strands in three layers.

See more: dye-kauffman-virtual-crossing-number p.1
Convention: all orientations of a move are moves, and each move may go in either direction. -/
def IsClassicalMove3 (X Y : OrientedDiagram) : Prop :=
  FlipsClassicalTriangle X Y ∨ FlipsClassicalTriangle Y X

instance (X Y : OrientedDiagram) : Decidable (IsClassicalMove3 X Y) := by
  unfold IsClassicalMove3; infer_instance

/-- A virtual Reidemeister move: the first, second or third move with all its crossings virtual,
or the mixed move, in which a strand with two virtual crossings slides past a classical crossing.
A strand never slides past a virtual crossing by two classical ones.

See more: dye-kauffman-virtual-crossing-number p.1
Convention: all orientations of a move are moves, and each move may go in either direction; the mixed move is counted among the virtual moves. -/
def IsVirtualMove (X Y : OrientedDiagram) : Prop :=
  (AddsCurl true X Y ∨ AddsCurl true Y X) ∨ (AddsVirtualBigon X Y ∨ AddsVirtualBigon Y X) ∨
    (FlipsVirtualTriangle X Y ∨ FlipsVirtualTriangle Y X) ∨
    (FlipsMixedTriangle X Y ∨ FlipsMixedTriangle Y X)

instance (X Y : OrientedDiagram) : Decidable (IsVirtualMove X Y) := by
  unfold IsVirtualMove; infer_instance

/-- The oriented diagrams `X` and `Y` represent the same virtual link: a finite sequence of
isotopies and of classical, virtual and mixed Reidemeister moves takes one to the other.  A virtual
link is a class of this equivalence relation.

See more: dye-kauffman-virtual-crossing-number p.1
Convention: the components are not numbered; the moves have all orientations and both directions. -/
def Equivalent (X Y : OrientedDiagram) : Prop :=
  Relation.EqvGen
    (fun U V => IsPlanarIsotopic U V ∨ IsClassicalMove1 U V ∨ IsClassicalMove2 U V ∨
      IsClassicalMove3 U V ∨ IsVirtualMove U V) X Y

/-- The virtual crossing number `v(K)` of the virtual link of `X`: the least number of virtual
crossings of a diagram that represents the same virtual link.

See more: dye-kauffman-virtual-crossing-number p.6 -/
noncomputable def virtualCrossingNumber (X : OrientedDiagram) : ℕ :=
  sInf {k | ∃ Y, X.Equivalent Y ∧ Y.numVirtual = k}

end Virtual.OrientedDiagram
