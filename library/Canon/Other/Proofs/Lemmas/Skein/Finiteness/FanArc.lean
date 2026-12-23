import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Squeeze
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Arcs in a disc between lines parallel to given rays

Near the centre of a disc the lines through the centre fan out, and far from it they are parallel
to a given ray at given offsets; a point of the leg with direction `α` and offset `τ` is found
from its depth `ρ`. An arc runs down one leg to a depth, across the polar angles in a thin annulus
and up another leg. It is traversed in unit time, with speed one half near its ends.

The plane is the shadow of a pillow: above a leg its half height falls from the middle value in
the inner part to the height of a half ellipse over the offset, and the framing turns from the
vertical to the horizontal direction across the leg.
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon.Skein

/-- The weight of the parallel lines against the fan: zero up to depth `1/8`, one from `3/16`. -/
def legWeight (ρ : ℝ) : ℝ :=
  smoothTransition (16 * ρ - 2)

/-- The share of the parallel part of a leg: zero up to depth `1/2`, one from `3/4`. -/
def legLevel (ρ : ℝ) : ℝ :=
  smoothTransition (4 * ρ - 2)

/-- The factor of the offset along a leg: twice the depth up to `1/2`, one from `3/4`. Its ratio
to the depth does not increase. -/
def legSpread (ρ : ℝ) : ℝ :=
  2 * (1 - legLevel ρ) * ρ + legLevel ρ

/-- The half height of the pillow of thickness `c` over a leg of offset `τ` at a depth. -/
def pillowHalfHeight (c τ ρ : ℝ) : ℝ :=
  c / 2 * √(1 - (legLevel ρ * τ / c) ^ 2)

/-- The height of a point over a leg on the upper (`ν = 1`) or lower (`ν = -1`) side of the
pillow, scaled by `r`. -/
def pillowHeight (c ν r τ ρ : ℝ) : ℝ :=
  r * (c / 2 + ν * pillowHalfHeight c τ ρ)

/-- The share of the horizontal direction in the framing over a leg: zero up to depth one, one
from depth two. -/
def framingShare (ρ : ℝ) : ℝ :=
  smoothTransition (ρ - 1)

/-- The framing over a leg: vertical inside, horizontal and outwards outside. -/
def legFraming (ν : ℝ) (P : ℝ × ℝ) (ρ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((1 - framingShare ρ) * ν) • !₂[0, 0, 1] +
    (framingShare ρ * Real.sign P.2) • radialVector (P.1 + π / 2)

/-- The point at depth `ρ` in the polar direction `θ`, moved onto the leg `P = (α, τ)` as far as
the weight at that depth says. -/
def fanPoint (P : ℝ × ℝ) (ρ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((1 - legWeight ρ) * ρ) • radialVector θ + (legWeight ρ * ρ) • radialVector P.1 +
    (legWeight ρ * (P.2 * legSpread ρ)) • radialVector (P.1 + π / 2)

/-- The polar direction in which a leg leaves the centre. -/
def legAngle (P : ℝ × ℝ) : ℝ :=
  P.1 + arctan (2 * P.2)

/-- The weight of the inner part of an arc at a time. -/
def arcTurn (t : ℝ) : ℝ :=
  smoothTransition (9 * t - 3) * smoothTransition (9 * (1 - t) - 3)

/-- The depth of an arc at a time: it goes down to the interval from `D` to `D + ε`. -/
def arcDepth (D ε t : ℝ) : ℝ :=
  (1 - arcTurn t) * (5 / 2 - min t (1 - t) / 2) + arcTurn t * (D + ε * (9 * (2 * t - 1) ^ 2))

/-- The share of the way between the two polar directions at a time. -/
def arcShare (t : ℝ) : ℝ :=
  smoothTransition (10 * t - 9 / 2)

/-- The leg over which an arc runs at a time. -/
def arcLeg (P Q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 2 then P else Q

/-- The point of the shadow of the arc from the leg `P` to the leg `Q` at a time. -/
def fanArc (P Q : ℝ × ℝ) (D ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fanPoint (arcLeg P Q t) (arcDepth D ε t)
    ((1 - arcShare t) * legAngle P + arcShare t * legAngle Q)

/-- The point of the arc between two legs on the side `ν` of the pillow scaled by `r`. -/
def pillowArc (c ν r : ℝ) (P Q : ℝ × ℝ) (D ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fanArc P Q D ε t + pillowHeight c ν r (arcLeg P Q t).2 (arcDepth D ε t) • !₂[0, 0, 1]

/-- The framing along the arc between two legs. -/
def pillowArcFraming (ν : ℝ) (P Q : ℝ × ℝ) (D ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  legFraming ν (arcLeg P Q t) (arcDepth D ε t)

/-- The first coordinate of a straight piece of a slab at a time: from `-3/2` to `3/2`, with
speed one half near the ends. -/
def slabProgress (t : ℝ) : ℝ :=
  -(3 / 2) + t / 2 + 5 / 2 * smoothTransition (3 * t - 1)

/-- The offsets, increasing, of the strands of a bundle at an end: on one side of the ray and less
than `c / 2` from it, to its left at an end `false` and to its right at an end `true`. -/
def strandOffset (c : ℝ) (s : Bool) {n : ℕ} (k : Fin n) : ℝ :=
  c / 2 * (((k : ℝ) + 1) / (n + 1) - if s then 1 else 0)

/-- The depth of the arc between two places of a row of `n`: arcs under others are less deep. -/
def rowDepth {n : ℕ} (i j : Fin n) : ℝ :=
  1 / 16 * (1 - |(i : ℝ) - j| / (n + 1))

/-- The thickness of the annuli of the arcs of a row of `n`. -/
def rowGap (n : ℕ) : ℝ :=
  1 / (64 * (n + 1))

/-- Reversed places at the other end have opposite offsets. -/
theorem strandOffset_rev (c : ℝ) (s : Bool) {n : ℕ} (k : Fin n) :
    strandOffset c (!s) k.rev = -strandOffset c s k := by
  have h : ((k.rev : ℕ) : ℝ) = n - (k + 1) := by
    rw [Fin.val_rev, Nat.cast_sub k.isLt]
    push_cast
    ring
  simp only [strandOffset, h]
  cases s <;> simp <;> field_simp <;> ring

/-- The offsets lie strictly inside half of the bundle, on the side of their end. -/
theorem strandOffset_mem {c : ℝ} (hc : 0 < c) (s : Bool) {n : ℕ} (k : Fin n) :
    -(endSign s * strandOffset c s k) ∈ Set.Ioo 0 (c / 2) := by
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have h₀ : 0 < ((k : ℝ) + 1) / (n + 1) := by positivity
  have h₁ : ((k : ℝ) + 1) / (n + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  cases s <;> simp [strandOffset, endSign] <;> constructor <;> nlinarith

/-- The offsets increase along the bundle. -/
theorem strandOffset_strictMono {c : ℝ} (hc : 0 < c) (s : Bool) {n : ℕ} :
    StrictMono (strandOffset c s : Fin n → ℝ) := fun i j h => by
  have : (i : ℝ) < j := by exact_mod_cast h
  simp only [strandOffset]
  gcongr

end Canon.Skein
