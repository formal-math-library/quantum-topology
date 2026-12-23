/-
The picture drawn by a diagram of a coloured ribbon graph: its crossings and its arcs.
-/
import Canon.RibbonDiagram.Basic
import Canon.Diagram.Component

/-!
# The picture of a diagram of a ribbon graph

A diagram of a coloured ribbon graph without coupons (`RibbonDiagramB`) is a picture in the plane
of strands that cross, twist, turn back and close up.  This file draws the picture: it lists the
crossings in the order in which the diagram gives them, numbers the arcs that run between them,
and records the colour and the direction of every strand.  The link diagram of a closed picture
is read off in `Canon/RibbonDiagram/LinkCode.lean` (`RibbonDiagramB.linkCode`), once the picture
is known to be one in the plane (`Canon/Lemmas/RibbonDiagram/Sweep/DrawnPlanar.lean`).

The picture is drawn with the source row at the bottom and the target row at the top, each row
from left to right.  An end `(V, +)` of a row is a strand coloured `V` that is directed upwards,
an end `(V, -)` a strand coloured `V` that is directed downwards.

## Main definitions

* `RibbonDiagramB.LinkState`: the part of a picture that has been drawn.
* `RibbonDiagramB.draw`: draws a diagram above given strands.
* `RibbonDiagramB.LinkState.edge`, `RibbonDiagramB.LinkState.out`: the pairing of the ends of the
  crossings by the arcs, and the directions of the strands at the crossings.
-/

universe v u

open CategoryTheory

namespace RibbonDiagramB

/-- The number of strands of a row of signed colours. -/
def width {C : Type u} : FreeMonoidalCategory (C × Bool) → ℕ
  | FreeMonoidalCategory.of _ => 1
  | FreeMonoidalCategory.unit => 0
  | FreeMonoidalCategory.tensor X Y => width X + width Y

/-- The entry of a quadruple at a place `0`, `1`, `2` or `3`. -/
def quad {α : Type*} (t : α × α × α × α) (i : ZMod 4) : α :=
  if i = 0 then t.1 else if i = 1 then t.2.1 else if i = 2 then t.2.2.1 else t.2.2.2

/-- A strand of a picture at the place where it meets a horizontal line: the number of the arc
to which this piece of strand belongs (an arc runs from a crossing to the next one), the colour
of the strand, and whether it is directed upwards. -/
abbrev LinkStrand (C : Type u) : Type u := ℕ × C × Bool

/-- A crossing of a picture.  Its four ends are taken counterclockwise from the bottom left:
bottom left, bottom right, top right, top left.  The record lists the strand that runs from the
bottom left to the top right, as it arrives from below, with the arc that ends at the bottom
left; the strand that runs from the bottom right to the top left, with the arc that ends at the
bottom right; the arc that ends at the top right; the arc that ends at the top left; and whether
the second strand passes over the first. -/
abbrev LinkCrossing (C : Type u) : Type u := LinkStrand C × LinkStrand C × ℕ × ℕ × Bool

/-- The part of a picture that has been drawn: the number of arcs numbered so far, which are the
arcs `0`, `1`, … below this number; the crossings in the order in which they were drawn; the
function that sends the number of an arc to the number under which the arc is known, two arcs
joined by a cap being one arc; the circles without crossings that have been closed, each with
its colour and with the mark that is true when it is run through counterclockwise; and a mark
that is false when a coupon was met. -/
abbrev LinkState (C : Type u) : Type u :=
  ℕ × List (LinkCrossing C) × (ℕ → ℕ) × List (C × Bool) × Bool

namespace LinkState

variable {C : Type u}

/-- The number of arcs numbered so far. -/
def fresh (s : LinkState C) : ℕ := s.1

/-- The crossings drawn so far, in the order in which they were drawn. -/
def crossings (s : LinkState C) : List (LinkCrossing C) := s.2.1

/-- The number under which an arc is known after the arcs joined by caps are identified. -/
def name (s : LinkState C) : ℕ → ℕ := s.2.2.1

/-- The circles without crossings closed so far, in the order in which they were closed: the
colour of each, and whether it is run through counterclockwise. -/
def circles (s : LinkState C) : List (C × Bool) := s.2.2.2.1

/-- Whether no coupon was met. -/
def ok (s : LinkState C) : Bool := s.2.2.2.2

/-- Draws one crossing: the strand `a`, arriving from the bottom left, crosses the strand `b`,
arriving from the bottom right, and `o` tells whether `b` passes over `a`.  The two strands
leave the crossing on two new arcs.  The result lists the strand `b`, which leaves at the top
left, then the strand `a`, which leaves at the top right, then the new state. -/
def cross (o : Bool) (a b : LinkStrand C) (s : LinkState C) :
    LinkStrand C × LinkStrand C × LinkState C :=
  ((s.fresh + 1, b.2), (s.fresh, a.2),
    (s.fresh + 2, s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)], s.name, s.circles, s.ok))

/-- The strand `a`, arriving from the left, crosses one after the other the strands of the list
`m`, which arrive from the right; all the crossings have the over bit `o`.  The result lists the
strands of `m` after the crossings, then the strand `a`, then the new state. -/
def crossOne (o : Bool) (a : LinkStrand C) :
    List (LinkStrand C) → LinkState C → List (LinkStrand C) × LinkStrand C × LinkState C
  | [], s => ([], a, s)
  | b :: m, s =>
    let r := cross o a b s
    let r' := crossOne o r.2.1 m r.2.2
    (r.1 :: r'.1, r'.2)

/-- The strands of the list `l`, arriving from the left, cross the strands of the list `m`,
arriving from the right: every strand of `l` crosses every strand of `m`, and all the crossings
have the over bit `o`.  The result lists the strands of `m`, which are now on the left, then the
strands of `l`, then the new state. -/
def crossRows (o : Bool) :
    List (LinkStrand C) → List (LinkStrand C) → LinkState C →
      List (LinkStrand C) × List (LinkStrand C) × LinkState C
  | [], m, s => (m, [], s)
  | a :: l, m, s =>
    let r := crossRows o l m s
    let r' := crossOne o a r.1 r.2.2
    (r'.1, r'.2.1 :: r.2.1, r'.2.2)

/-- Draws a curl on the strand `a`: the strand goes through a new crossing from the bottom left
to the top right, turns to the right around a loop, which is a new arc, comes back to the
crossing at the bottom right and leaves it at the top left on another new arc.  When `o` is
false the first passage is the upper one and the curl is positive, whichever way the strand is
directed; when `o` is true the curl is negative. -/
def curl (o : Bool) (a : LinkStrand C) (s : LinkState C) : LinkStrand C × LinkState C :=
  ((s.fresh + 1, a.2),
    (s.fresh + 2, s.crossings ++ [(a, (s.fresh, a.2), s.fresh, s.fresh + 1, o)], s.name,
      s.circles, s.ok))

/-- Draws a full twist of the band of parallel strands `l`: the empty band is left alone, and
the band of a strand `a` followed by the strands `m` gets a curl on `a`, a full twist of `m`,
and then the two crossings in which `a` goes across `m` and `m` goes across `a`.  When `o` is
false this is the positive full twist, when `o` is true the negative one. -/
def fullTwist (o : Bool) : List (LinkStrand C) → LinkState C → List (LinkStrand C) × LinkState C
  | [], s => ([], s)
  | a :: m, s =>
    let k := curl o a s
    let t := fullTwist o m k.2
    let r := crossRows o [k.1] t.1 t.2
    let r' := crossRows o r.1 r.2.1 r.2.2
    (r'.1 ++ r'.2.1, r'.2.2)

/-- The darts of a picture with `n` crossings, crossing after crossing. -/
def darts (n : ℕ) : List (Fin n × ZMod 4) :=
  (List.finRange n).flatMap fun c => [(c, 0), (c, 1), (c, 2), (c, 3)]

theorem mem_darts {n : ℕ} (d : Fin n × ZMod 4) : d ∈ darts n := by
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨c, i⟩ := d
  refine List.mem_flatMap.mpr ⟨c, List.mem_finRange c, ?_⟩
  rcases key i with rfl | rfl | rfl | rfl <;> simp

/-- The arc that ends at the end `d.2` of the crossing `d.1`, under the number by which it is
known at the end of the drawing. -/
def arcAt (s : LinkState C) (d : Fin s.crossings.length × ZMod 4) : ℕ :=
  s.name (quad ((s.crossings.get d.1).1.1, (s.crossings.get d.1).2.1.1,
    (s.crossings.get d.1).2.2.1, (s.crossings.get d.1).2.2.2.1) d.2)

/-- The other end of the arc that ends at `d`: the first end of a crossing, other than `d`, at
which the same arc ends; `d` itself if there is none. -/
def edge (s : LinkState C) (d : Fin s.crossings.length × ZMod 4) :
    Fin s.crossings.length × ZMod 4 :=
  ((darts s.crossings.length).find? fun e => decide (e ≠ d ∧ s.arcAt e = s.arcAt d)).getD d

/-- Whether the strand leaves the crossing `d.1` at its end `d.2`: a strand directed upwards
leaves at the top, a strand directed downwards at the bottom. -/
def out (s : LinkState C) (d : Fin s.crossings.length × ZMod 4) : Bool :=
  quad (!(s.crossings.get d.1).1.2.2, !(s.crossings.get d.1).2.1.2.2,
    (s.crossings.get d.1).1.2.2, (s.crossings.get d.1).2.1.2.2) d.2

theorem out_opp (s : LinkState C) (d : Fin s.crossings.length × ZMod 4) :
    s.out (d.1, d.2 + 2) = !s.out d := by
  have key : ∀ (x y : Bool) (i : ZMod 4),
      quad (!x, !y, x, y) (i + 2) = !quad (!x, !y, x, y) i := by decide
  exact key _ _ _

end LinkState

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Draws a diagram `T` above the strands `l` that arrive at its source row, listed from left to
right, and after the part `s` of the picture; the result lists the strands that leave `T` at its
target row and the new state.

* Parallel strands and rebracketings change nothing; `comp f g` draws `f` and then `g` above
  it; `tensor f g` draws `f` above the first strands of `l`, as many as the source row of `f`
  has, and `g` above the others.
* `crossing X Y`: the first strands of `l`, as many as `X` has, cross the others from the
  bottom left to the top right and pass over them.  `crossingInv X Y`: the first strands, as
  many as `Y` has, cross the others from the bottom left to the top right and pass under them.
* `twist X` draws the positive full twist of the band `l`, `twistInv X` the negative one.
* `cup V` draws a new arc with its two ends at the top, the left one directed upwards and the
  right one downwards, both coloured `V`.
* `cap V` joins the arcs of the two strands of `l`: the arc of the second is known from now on
  by the number of the arc of the first.  If they are the same arc, the cap closes it into a
  circle without crossings, which has the colour of the first strand and is run through
  counterclockwise when the second strand, on the right, is directed upwards.  If `l` does not
  consist of two strands, the mark `ok` becomes false.
* A coupon makes the mark `ok` false. -/
def draw : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y →
    List (LinkStrand C) → LinkState C → List (LinkStrand C) × LinkState C
  | _, _, RibbonDiagramB.id _, l, s => (l, s)
  | _, _, RibbonDiagramB.comp f g, l, s =>
    let r := draw f l s
    draw g r.1 r.2
  | _, _, @RibbonDiagramB.tensor _ _ _ _ X₁ _ _ _ f g, l, s =>
    let r := draw f (l.take (width X₁)) s
    let r' := draw g (l.drop (width X₁)) r.2
    (r.1 ++ r'.1, r'.2)
  | _, _, RibbonDiagramB.struct _, l, s => (l, s)
  | _, _, RibbonDiagramB.crossing X _, l, s =>
    let r := LinkState.crossRows false (l.take (width X)) (l.drop (width X)) s
    (r.1 ++ r.2.1, r.2.2)
  | _, _, RibbonDiagramB.crossingInv _ Y, l, s =>
    let r := LinkState.crossRows true (l.take (width Y)) (l.drop (width Y)) s
    (r.1 ++ r.2.1, r.2.2)
  | _, _, RibbonDiagramB.twist _, l, s => LinkState.fullTwist false l s
  | _, _, RibbonDiagramB.twistInv _, l, s => LinkState.fullTwist true l s
  | _, _, RibbonDiagramB.cup V, _, s =>
    ([(s.fresh, V, true), (s.fresh, V, false)],
      (s.fresh + 1, s.crossings, s.name, s.circles, s.ok))
  | _, _, RibbonDiagramB.cap _, l, s =>
    match l with
    | [a, b] =>
      if s.name a.1 = s.name b.1 then
        ([], (s.fresh, s.crossings, s.name, s.circles ++ [(a.2.1, b.2.2)], s.ok))
      else ([], (s.fresh, s.crossings,
        fun x => if s.name x = s.name b.1 then s.name a.1 else s.name x, s.circles, s.ok))
    | _ => ([], (s.fresh, s.crossings, s.name, s.circles, false))
  | _, _, RibbonDiagramB.coupon _ _ _, _, s =>
    ([], (s.fresh, s.crossings, s.name, s.circles, false))

end RibbonDiagramB
