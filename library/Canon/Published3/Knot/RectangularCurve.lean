/-
Closed curves in space that draw a rectangular diagram.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Closed curves with a rectangular diagram

A rectangular diagram of a knot is a diagram made of vertical and horizontal arcs of the plane, no
two of them on the same line, in which the vertical arc is the upper one at every crossing.  Here
the knot is a closed curve in `ℝ³` with a given parameter for each corner of its diagram.

## Main definitions

* `Published3.IsRectangularCurve s t τ c`: the closed curve `c` has the rectangular diagram with the
  vertical arcs on the lines of the numbers `s k`, the horizontal arcs on the lines of the numbers
  `t k`, and the corners at the parameters `τ m`.
-/

namespace Published3

variable {n : ℕ}

/-- Between the parameters `a` and `b` the projection of the curve `c` to the plane runs, without a
stop or a turn, along a line parallel to an axis: the coordinate `i` has the value `r` and the
coordinate `j` is strictly monotone. -/
def RunsParallel (c : ℝ → EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) (r a b : ℝ) : Prop :=
  (∀ u ∈ Set.Icc a b, c u i = r) ∧
    (StrictMonoOn (fun u => c u j) (Set.Icc a b) ∨ StrictAntiOn (fun u => c u j) (Set.Icc a b))

/-- The closed curve `c` in `ℝ³` has a **rectangular diagram** with `n` vertical and `n` horizontal
arcs: its projection to the plane runs alternately along the vertical line of the first coordinate
`s k` and along the horizontal line of the second coordinate `t k`, for `k` modulo `n`.  The
vertical arc number `k` is drawn between the parameters `τ (2 k)` and `τ (2 k + 1)` and the
horizontal arc number `k` between `τ (2 k + 1)` and `τ (2 k + 2)`.  No two arcs lie on the same
line, and where two arcs meet that do not follow each other along the curve, the vertical arc passes
over the horizontal one.

See more: lackenby-polynomial-reidemeister p.5
Convention: the source defines the diagrams of links, here one closed curve is drawn; it has period `2π`, its projection forgets the third coordinate, and larger values of this coordinate are nearer to the viewer. -/
structure IsRectangularCurve (s t : ZMod n → ℝ) (τ : ℤ → ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  injective_vertical : Function.Injective s
  injective_horizontal : Function.Injective t
  continuous : Continuous c
  periodic : Function.Periodic c (2 * Real.pi)
  strictMono : StrictMono τ
  corner_add : ∀ m, τ (m + 2 * n) = τ m + 2 * Real.pi
  vertical : ∀ k : ℤ, RunsParallel c 0 1 (s k) (τ (2 * k)) (τ (2 * k + 1))
  horizontal : ∀ k : ℤ, RunsParallel c 1 0 (t k) (τ (2 * k + 1)) (τ (2 * k + 2))
  over : ∀ j k : ℤ, (j : ZMod n) ≠ k → (j : ZMod n) ≠ k + 1 →
    ∀ u ∈ Set.Icc (τ (2 * j)) (τ (2 * j + 1)), ∀ v ∈ Set.Icc (τ (2 * k + 1)) (τ (2 * k + 2)),
      c u 0 = c v 0 → c u 1 = c v 1 → c v 2 < c u 2

end Published3
