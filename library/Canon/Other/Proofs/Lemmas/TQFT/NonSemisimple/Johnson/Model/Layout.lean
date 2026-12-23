import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand

/-!
# Where the legs of the model graph run

The model graph is a spine in the handlebody, drawn in the plane of the holes, its mirror image
beside the handlebody and nearer to the eye, and arcs over the top sheet between the two. Here are
the horizontal coordinates of the legs of the spine as functions of the height: every hole has a
left and a right leg on two tracks at the left of the holes, the right leg swings round to the right
of its hole and the left leg of the hole of the pair passes that hole in the middle of the left
half of the handlebody.

## Main definitions

* `Canon.JohnsonModel.Layout`: the genus, the hole of the pair and the number of points.
* `Canon.JohnsonModel.Layout.leftLeg`, `Canon.JohnsonModel.Layout.rightLeg`: the legs of a hole.
* `Canon.JohnsonModel.Layout.pointLeg`: the legs through the points.
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon.JohnsonModel

open StandardSurface (holeAbscissa arcMiddle)

/-- The transition from zero at `a` to one at `b`. -/
def ramp (a b h : ℝ) : ℝ := smoothTransition ((h - a) / (b - a))

/-- A window: one up to half, zero from thirteen twentieths on. -/
def window (d : ℝ) : ℝ := ramp (-(13 / 20)) (-(1 / 2)) d * (1 - ramp (1 / 2) (13 / 20) d)

/-- One or zero. -/
def bit (s : Bool) : ℝ := cond s 1 0

/-- The size of the model: the genus, the hole of the bounding pair and the number of points. -/
structure Layout where
  /-- The number of holes. -/
  genus : ℕ
  /-- The hole of the pair. -/
  pair : ℕ
  /-- The number of points. -/
  points : ℕ
  pair_lt : pair < genus

namespace Layout

variable (l : Layout)

/-- The axis of the mirror. -/
def centre : ℝ := 3 * (l.genus : ℝ) + 4

/-- The height of the lower coupon of the spine or of its mirror at the top. -/
def lowerTop (m : Bool) : ℝ := cond m (-(3 / 4)) (-(9 / 10))

/-- The height of the upper coupon at the bottom. -/
def upperBottom (m : Bool) : ℝ := holeAbscissa l.pair + cond m (149 / 100) (145 / 100)

/-- The height of the upper coupon at the top. -/
def upperTop (m : Bool) : ℝ := holeAbscissa l.pair + cond m (152 / 100) (148 / 100)

/-- The height of the top of a loop. -/
def loopTop (i : ℕ) (m : Bool) : ℝ := holeAbscissa i + cond m (104 / 100) (102 / 100)

/-- The track of a leg, to the left of the holes, higher holes further left. -/
def track (i : ℕ) (s : Bool) : ℝ :=
  -2 + 7 / 10 * (2 * ((l.genus : ℝ) - i) - 1 + bit s) / (2 * l.genus + 1)

/-- The place of a leg on the lower coupon. -/
def lowerPort (i : ℕ) (s : Bool) : ℝ :=
  -2 + 5 / 2 * (2 * ((l.pair : ℝ) - i) + bit s + 1) / (2 * l.pair + l.points + 3)

/-- The place of the leg of a point on the lower coupon. -/
def pointPort (j : ℕ) : ℝ :=
  -2 + 5 / 2 * (2 * l.pair + j + 3) / (2 * l.pair + l.points + 3)

/-- The place of a leg of the pair on the upper coupon. -/
def middlePort (s : Bool) : ℝ := -2 + 7 / 10 * (bit s + 1) / 3

/-- The place of a leg on the top of the upper coupon. -/
def upperPort (i : ℕ) (s : Bool) : ℝ :=
  -2 + 7 / 10 * (2 * ((l.genus : ℝ) - i) - 1 + bit s) /
    (2 * ((l.genus : ℝ) - l.pair) - 1)

/-- A leg running from its coupon to its track. -/
def base (i : ℕ) (s : Bool) (h : ℝ) : ℝ :=
  if i < l.pair then
    l.lowerPort i s + (l.track i s - l.lowerPort i s) * ramp (-(1 / 2)) (-(3 / 10)) h
  else if i = l.pair then
    l.lowerPort i s + (l.track i s - l.lowerPort i s) * ramp (-(1 / 2)) (-(3 / 10)) h +
      (middlePort s - l.track i s) *
        ramp (holeAbscissa i + 141 / 100) (holeAbscissa i + 144 / 100) h
  else
    l.upperPort i s + (l.track i s - l.upperPort i s) *
      ramp (holeAbscissa l.pair + 153 / 100) (holeAbscissa l.pair + 158 / 100) h

/-- How far a right leg has swung to the right of its hole. -/
def swing (i : ℕ) (h : ℝ) : ℝ :=
  ramp (holeAbscissa i - 14 / 10) (holeAbscissa i - 105 / 100) h *
    (1 - ramp (holeAbscissa i + 105 / 100) (holeAbscissa i + 14 / 10) h)

/-- The path to the right of a hole, along the middle between the hole and the rim over it. -/
def rightPath (i : ℕ) (h : ℝ) : ℝ :=
  3 / 2 + window (h - holeAbscissa i) * (arcMiddle l.genus i h - 3 / 2)

/-- The right leg of a hole. -/
def rightLeg (i : ℕ) (h : ℝ) : ℝ :=
  l.base i true h + swing i h * (l.rightPath i h - l.base i true h)

/-- The left leg of a hole. -/
def leftLeg (i : ℕ) (h : ℝ) : ℝ :=
  if i = l.pair then
    l.base i false h +
      window (h - holeAbscissa i) * (-arcMiddle l.genus i h - l.base i false h)
  else l.base i false h

/-- A leg of a hole. -/
def leg (i : ℕ) : Bool → ℝ → ℝ
  | false => l.leftLeg i
  | true => l.rightLeg i

/-- The track through a point. -/
def pointTrack (j : ℕ) : ℝ := ((j : ℝ) + 1) / (2 * ((l.points : ℝ) + 1))

/-- The leg through a point. -/
def pointLeg (j : ℕ) (h : ℝ) : ℝ :=
  l.pointPort j + (l.pointTrack j - l.pointPort j) * ramp (-(1 / 2)) (-(3 / 10)) h

/-- The height of the top of the arc through a point. -/
def pointTop (j : ℕ) : ℝ := 3 / 2 - 1 / 2 * ((j : ℝ) + 1) / ((l.points : ℝ) + 1)

/-- The depth of the mirror. -/
def depth : ℝ := 2 * √HandlebodyProfile.edge

/-- The depth of the leg through a point: it rises through the top sheet at height `3/10`. -/
def lift (h : ℝ) : ℝ := depth * ramp (1 / 10) (1 / 2) h

end Layout

end Canon.JohnsonModel

end
