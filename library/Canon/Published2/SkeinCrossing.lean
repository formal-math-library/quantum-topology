/-
Positive crossings of framed oriented links in oriented 3-manifolds.
-/
import Canon.Published2.FramedCrossing.Basic

/-!
# Positive crossings of framed oriented links

The skein relations of framed oriented links in an oriented 3-manifold compare links that differ in
a ball, where one of them shows a positive crossing. In the picture the annuli lie parallel to the
page, with the same side up.

## Main definitions

* `Published2.SkeinCrossing.IsPositiveCrossing o b φ i j`: in the ball `φ` the band `b i` passes
  over the band `b j` in a positive crossing.
-/

namespace Published2.SkeinCrossing

open Set Skein FramedCrossing
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) {n : ℕ}

/-- The framed oriented link with the bands `b` has a **positive crossing** in the oriented
coordinate ball `φ`, in which the band `b i` passes over the band `b j`: the link in the ball is the
standard crossing, its upper strand runs in the direction of the first axis and its lower strand in
the direction of the second axis, and the same side of the two bands is up.

See more: morton-samuelson-homflypt-skein-algebra p.8
See more: abdiel-frohman-frobenius p.3
Convention: the ball is a coordinate cube; a band runs in the direction of its first parameter, and its edge with the second parameter `1` is on the left in the picture, also when the strands belong to different components; turning a band over achieves this. -/
def IsPositiveCrossing (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (i j : Fin n) :
    Prop :=
  IsCrossing o b φ i j ∧
    (∃ t₀ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₀ + c * t, s) = φ (overStrip (t, s))) ∧
    ∃ t₀ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b j (t₀ + c * t, -s) = φ (underStrip (t, s))

end Published2.SkeinCrossing
