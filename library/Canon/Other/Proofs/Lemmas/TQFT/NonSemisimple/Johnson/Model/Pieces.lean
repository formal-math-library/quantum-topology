import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Arch
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Layout
import Canon.Other.Proofs.Skein.RibbonDrawing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The pieces of the model graph

The spine has a coupon below all holes and one above the hole of the pair, joined by the two legs of
that hole; each other hole has a loop on the coupon on its side of it. The mirror of the spine is
nearer to the eye than the handlebody, the legs through the points join the two lower coupons, and
round the right leg of each hole and its mirror runs a circle, in front above and behind below.
Everything is framed to the left in the plane of the drawing.

## Main definitions

* `Canon.JohnsonModel.Colouring`: the colours and directions of legs, points and circles.
* `Canon.JohnsonModel.Boxes`: morphisms for the four coupons.
* `Canon.JohnsonModel.pieces`: the circles, arcs and coupons of the model graph.
-/

noncomputable section

open Real
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

universe u v

variable {κ : Type u}

/-- The colours and directions of the legs that start upwards on the left of each hole, of the
right leg of the pair and of the points, and the colours of the circles. The left leg of the pair
is the one listed at its hole. -/
structure Colouring (l : Layout) (κ : Type u) where
  /-- The left leg of each hole, read upwards. -/
  left : Fin l.genus → TangleEnd κ
  /-- The right leg of the hole of the pair, read upwards. -/
  right : TangleEnd κ
  /-- The leg through each point, read upwards at the lower coupon. -/
  point : Fin l.points → TangleEnd κ
  /-- The circles. -/
  circle : Fin l.genus → κ

variable {l : Layout}

namespace Colouring

variable (C : Colouring l κ)

/-- A leg of a hole read upwards: off the pair the right one is the left one turned back. -/
def legEnd (i : Fin l.genus) : Bool → TangleEnd κ
  | false => C.left i
  | true => if i.1 = l.pair then C.right else (C.left i).flip

/-- The top of the lower coupon. -/
def lowerEnds : List (TangleEnd κ) :=
  List.ofFn (fun j : Fin (2 * l.pair + 2) =>
    C.legEnd ⟨l.pair - j / 2, (Nat.sub_le _ _).trans_lt l.pair_lt⟩ (j.1 % 2 == 1)) ++
      List.ofFn C.point

/-- The bottom of the upper coupon. -/
def middleEnds : List (TangleEnd κ) :=
  [C.legEnd ⟨l.pair, l.pair_lt⟩ false, C.legEnd ⟨l.pair, l.pair_lt⟩ true]

/-- The top of the upper coupon. -/
def upperEnds : List (TangleEnd κ) :=
  List.ofFn fun j : Fin (2 * (l.genus - 1 - l.pair)) =>
    C.legEnd ⟨l.genus - 1 - j / 2, by have := l.pair_lt; omega⟩ (j.1 % 2 == 1)

/-- The ends of a row in the mirror: turned back, in the opposite order. -/
def mirrorEnds (s : List (TangleEnd κ)) : List (TangleEnd κ) := s.reverse.map TangleEnd.flip

end Colouring

/-- Morphisms for the coupons of the spine and of its mirror. -/
structure Boxes (C : Colouring l κ)
    (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v) where
  /-- The lower coupon of the spine. -/
  lower : Coupon [] C.lowerEnds
  /-- The lower coupon of the mirror. -/
  lowerMirror : Coupon [] (Colouring.mirrorEnds C.lowerEnds)
  /-- The upper coupon of the spine. -/
  upper : Coupon C.middleEnds C.upperEnds
  /-- The upper coupon of the mirror. -/
  upperMirror : Coupon (Colouring.mirrorEnds C.middleEnds) (Colouring.mirrorEnds C.upperEnds)

/-- The arcs: loops of holes off the pair, the legs of the pair, each in the spine or its mirror,
and the arcs through the points. -/
abbrev Arc (l : Layout) : Type :=
  ({i : Fin l.genus // i.1 ≠ l.pair} × Bool) ⊕ (Bool × Bool) ⊕ Fin l.points

variable (l) in
/-- The point at abscissa `X` and height `h` of the spine or of its mirror. -/
def place (m : Bool) (X h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  bif m then !₂[2 * l.centre - X, h, Layout.depth] else !₂[X, h, 0]

variable (l) in
/-- The run of an arc, from the coupon below or, for loops above the pair, from the coupon beside
the hole, with the parameter. -/
def arcPath : Arc l → ℝ → EuclideanSpace ℝ (Fin 3)
  | .inl (i, m) =>
      arch (fun h => place l m (l.leg i.1 false h) h) (fun h => place l m (l.leg i.1 true h) h)
        (1 / 10) (Layout.loopTop i.1.1 m)
        (if i.1.1 < l.pair then Layout.lowerTop m else l.upperTop m)
        (if i.1.1 < l.pair then Layout.lowerTop m else l.upperTop m)
  | .inr (.inl (s, m)) => fun t =>
      place l m (l.leg l.pair s
        (Layout.lowerTop m + (l.upperBottom m - Layout.lowerTop m) * t))
        (Layout.lowerTop m + (l.upperBottom m - Layout.lowerTop m) * t)
  | .inr (.inr j) =>
      arch (fun h => !₂[l.pointLeg j h, h, Layout.lift h])
        (fun h => !₂[2 * l.centre - l.pointLeg j h, h, Layout.depth])
        (1 / (4 * ((l.points : ℝ) + 1))) (l.pointTop j) (Layout.lowerTop false)
        (Layout.lowerTop true)

/-- The colour and the direction of an arc at the start of its run. -/
def arcEnd (C : Colouring l κ) : Arc l → TangleEnd κ
  | .inl (i, m) => bif m then (C.legEnd i.1 false).flip else C.legEnd i.1 false
  | .inr (.inl (s, m)) =>
      bif m then (C.legEnd ⟨l.pair, l.pair_lt⟩ s).flip else C.legEnd ⟨l.pair, l.pair_lt⟩ s
  | .inr (.inr j) => C.point j

/-- The core of an arc, along its direction. -/
def arcCore (C : Colouring l κ) (e : Arc l) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  arcPath l e (bif (arcEnd C e).2 then t else 1 - t)

/-- The stretch of the projection of a circle, steep only over the middle half. -/
def spread (l : Layout) (v : ℝ) : ℝ :=
  (1 - 1 / (4 * (l.centre - 1 / 2))) * (2 * smoothTransition (v + 1 / 2) - 1) +
    v / (4 * (l.centre - 1 / 2))

/-- The circle round the right leg of hole `i` and its mirror. -/
def ring (l : Layout) (i : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(l.centre - 1 / 2) * (1 + spread l (cos (-(2 * π * t)))),
    StandardSurface.holeAbscissa i + 3 / 4 +
      (sin (-(2 * π * t)) + cos (-(2 * π * t))) / 20,
    1 + 4 * sin (-(2 * π * t))]

/-- A curve with the normal to the left in the plane of the drawing. -/
def leftBand (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨c t, leftField (deriv c t)⟩

/-- The four coupons, as rectangles in their planes: lower, upper, and their mirrors. -/
def couponSquare (l : Layout) : Fin 4 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![Skein.flatCoupon !₂[-2, -1, 0] (5 / 2) (1 / 10),
    Skein.flatCoupon !₂[2 * l.centre - 1 / 2, -(17 / 20), Layout.depth] (5 / 2) (1 / 10),
    Skein.flatCoupon !₂[-2, l.upperBottom false, 0] (7 / 10) (3 / 100),
    Skein.flatCoupon !₂[2 * l.centre + 13 / 10, l.upperBottom true, Layout.depth]
      (7 / 10) (3 / 100)]

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The pieces of the model graph. -/
def pieces (C : Colouring l κ) (B : Boxes C Coupon) :
    RibbonPieces κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numLoops := l.genus
  numEdges := Fintype.card (Arc l)
  numCoupons := 4
  loop i := leftBand (ring l i)
  edge i := leftBand (arcCore C ((Fintype.equivFin (Arc l)).symm i))
  coupon := couponSquare l
  loopColour := C.circle
  edgeColour i := (arcEnd C ((Fintype.equivFin (Arc l)).symm i)).1
  label := ![⟨[], C.lowerEnds, B.lower⟩, ⟨[], Colouring.mirrorEnds C.lowerEnds, B.lowerMirror⟩,
    ⟨C.middleEnds, C.upperEnds, B.upper⟩,
    ⟨Colouring.mirrorEnds C.middleEnds, Colouring.mirrorEnds C.upperEnds, B.upperMirror⟩]

end Canon.JohnsonModel

end
