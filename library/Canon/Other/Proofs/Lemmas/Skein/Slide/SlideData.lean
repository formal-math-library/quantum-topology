import Canon.Other.Proofs.Manifold.Surgery.KirbyMove
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Two framed curves at the sides of a band

The normal form of a band between a framed curve `a` and a framed curve `b`: in a positive chart
they run up the side `x = -1` and down the side `x = 1` on the first quarter of their period,
framed by the vertical vector of the chart exactly, and `b` bounds on its lower side an annulus
that misses the band, the curve `a` and a closed set of spectators.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Skein.Slide

/-- The vertical vector of a chart at a point. -/
def chartVertical (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ φ q (EuclideanSpace.single 2 1)

/-- A framed curve `a` and a framed curve `b` at the two sides of a band in a positive chart `φ`,
with spectators `S`. -/
structure SlideData (S : Set (EuclideanSpace ℝ (Fin 3))) where
  /-- The chart of the band. -/
  φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- The curve at the side `x = -1`. -/
  a : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The curve at the side `x = 1`. -/
  b : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The framing of `a`. -/
  va : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The framing of `b`. -/
  vb : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The width of the annulus below `b`. -/
  width : ℝ
  width_pos : 0 < width
  smooth_chart : ContDiff ℝ ∞ φ
  injective_chart : Function.Injective φ
  pos_chart : ∀ q, 0 < Matrix.det
    (Matrix.of fun i k => fderiv ℝ φ q (EuclideanSpace.single k 1) i)
  smooth_a : ContDiff ℝ ∞ a
  smooth_b : ContDiff ℝ ∞ b
  smooth_va : ContDiff ℝ ∞ va
  smooth_vb : ContDiff ℝ ∞ vb
  periodic_a : Function.Periodic a 1
  periodic_b : Function.Periodic b 1
  periodic_va : Function.Periodic va 1
  periodic_vb : Function.Periodic vb 1
  side_a : ∀ t ∈ Icc (0 : ℝ) (1 / 4), a t = φ !₂[-1, 16 * t - 2, 0] ∧
    va t = chartVertical φ !₂[-1, 16 * t - 2, 0]
  side_b : ∀ t ∈ Icc (0 : ℝ) (1 / 4), b t = φ !₂[1, 2 - 16 * t, 0] ∧
    vb t = chartVertical φ !₂[1, 2 - 16 * t, 0]
  cube_a : ∀ t, ∀ q ∈ bandCube, φ q = a t → q ∈ bandSide (-1)
  cube_b : ∀ t, ∀ q ∈ bandCube, φ q = b t → q ∈ bandSide 1
  injective_a : ∀ s t, a s = a t → ∃ k : ℤ, t = s + k
  independent_a : ∀ t, LinearIndependent ℝ ![deriv a t, va t]
  independent_b : ∀ s ∈ Icc 0 width, ∀ t,
    LinearIndependent ℝ ![deriv (fun u => b u - s • vb u) t, vb t]
  injective_annulus : ∀ s ∈ Icc 0 width, ∀ r ∈ Icc 0 width, ∀ t u,
    b t - s • vb t = b u - r • vb u → s = r ∧ ∃ k : ℤ, u = t + k
  annulus_ne_a : ∀ s ∈ Icc 0 width, ∀ t u, b t - s • vb t ≠ a u
  annulus_ne_band : ∀ s ∈ Ioc 0 width, ∀ t, ∀ q ∈ bandCube, q 2 = 0 → φ q ≠ b t - s • vb t
  isClosed_spectators : IsClosed S
  spectators_a : ∀ t, a t ∉ S
  spectators_annulus : ∀ s ∈ Icc 0 width, ∀ t, b t - s • vb t ∉ S
  spectators_cube : Disjoint (φ '' bandCube) S

end Canon.Skein.Slide
