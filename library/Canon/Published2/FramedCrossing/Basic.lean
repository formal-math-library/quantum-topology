import Canon.Knot.Standard
import Canon.Skein.Module

/-!
# Crossings of framed links

A framed link in an oriented 3-manifold shows a crossing in a coordinate ball when one of its bands
passes there over another one, or over another piece of itself. Changing the crossing exchanges the
heights of the two pieces. Smoothing it replaces them by two pieces that do not cross and join the
same four ends in one of the two other ways.

## Main definitions

* `Published2.FramedCrossing.IsCrossing o b φ i j`: in the ball `φ` the band `b i` passes over the
  band `b j`.
* `Published2.FramedCrossing.IsCrossingChange o b b'`: the framed links with the bands `b` and `b'`
  differ by a crossing change.
* `Published2.FramedCrossing.smoothing φ s L`: the framed link `L` with its crossing in the ball `φ`
  smoothed.
-/

noncomputable section

namespace Published2.FramedCrossing

open Skein
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Oriented

variable [IsManifold I ∞ M] (o : Manifold.Orientation I M) {n : ℕ}

/-- The framed link with the bands `b` has a **crossing** in the oriented coordinate ball `φ`, in
which the band `b i` passes over the band `b j`: the part of the link in the ball is the standard
crossing, whose upper strand is a piece of `b i` and whose lower strand is a piece of `b j`, both
run through lengthwise. The two strands may belong to one band, `i = j`.

See more: przytycki-fundamentals-kbsm p.5
See more: frohman-gelca-torus p.2
Convention: the ball is a coordinate cube, whose first axis is the upper strand. -/
def IsCrossing (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (i j : Fin n) : Prop :=
  IsBandFamily I b ∧ IsOrientedBall o φ ∧
    bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    IsCrossStrip (fun _ : Fin 1 => b i) φ overStrip ∧
    IsCrossStrip (fun _ : Fin 1 => b j) φ underStrip

/-- The framed links with the bands `b` and `b'` differ by a **crossing change**: the first has a
crossing in some ball, outside which the two are the same, and inside which the heights of the
second are those of the first with the opposite sign, so that the upper strand becomes the lower
one.

See more: przytycki-skein-modules-handbook p.39
See more: abdiel-frohman-frobenius p.5
Convention: the links are unoriented, so that neither of the two crossings is the positive one; they are given by parametrised annuli, which the change leaves as they are outside the ball. -/
def IsCrossingChange (b b' : Fin n → ℝ × ℝ → M) : Prop :=
  ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (i j : Fin n), IsCrossing o b φ i j ∧ IsBandFamily I b' ∧
    ∀ k s t, |t| ≤ 1 → (b k (s, t) ∉ φ '' standardBall → b' k (s, t) = b k (s, t)) ∧
      ∀ p ∈ standardBall, b k (s, t) = φ p → b' k (s, t) = φ (Knot.mirrorMap p)

end Oriented

/-- The framed link `L` with its crossing in the ball `φ` replaced by one of its two **smoothings**:
outside the ball `L` is kept, and inside it stands the `0`-smoothing if `s` is `false` and the
`∞`-smoothing if `s` is `true`.

See more: przytycki-fundamentals-kbsm p.5
See more: frohman-gelca-torus p.2
Convention: in the skein relation the `0`-smoothing has the coefficient `A`, the `∞`-smoothing the coefficient `A⁻¹`; a framed link is written as its set of points, and the result is one unless the two strands belong to one band that turns over between them. -/
def smoothing (φ : EuclideanSpace ℝ (Fin 3) → M) (s : Bool) (L : Set M) : Set M :=
  L \ φ '' standardBall ∪ φ '' ((if s then inftySmoothing else zeroSmoothing) ∩ standardBall)

end Published2.FramedCrossing
