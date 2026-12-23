import Canon.Other.Proofs.Manifold.Hyperbolic.Space.Model
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Distance and Möbius transformations in coordinates

The distance of two points of the upper half-space and the Poincaré extension of the Möbius
transformation of a matrix in `SL(2, ℂ)`, by their formulas in the coordinates `(z, t)`.
-/

noncomputable section

open Real
open scoped ComplexConjugate MatrixGroups

namespace Canon

namespace UpperHalfSpace3

variable (p q : UpperHalfSpace3)

/-- The hyperbolic distance `2 arsinh (|p - q| / (2 √(s t)))` between points of heights `s`
and `t`, where `|p - q|` is Euclidean; equivalently `cosh d = 1 + |p - q|² / (2 s t)`.

-/
def hyperbolicDist : ℝ :=
  2 * arsinh (dist p.toEuclidean q.toEuclidean / (2 * √(p.height * q.height)))

/-- The factor `|cz + d|² + |c|² t²` by which `g = !![a, b; c, d]` divides the height at
`(z, t)`. -/
def heightFactor (g : SL(2, ℂ)) : ℝ :=
  Complex.normSq (g 1 0 * p.base + g 1 1) + Complex.normSq (g 1 0) * p.height ^ 2

theorem heightFactor_pos (g : SL(2, ℂ)) : 0 < p.heightFactor g := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := fun hd => by simp [hc, hd] at h
    simpa [heightFactor, hc] using Complex.normSq_pos.2 hd
  · have := Complex.normSq_pos.2 hc
    have := Complex.normSq_nonneg (g 1 0 * p.base + g 1 1)
    have := p.height_pos
    rw [heightFactor]
    positivity

/-- The Poincaré extension of the Möbius transformation of `g = !![a, b; c, d] ∈ SL(2, ℂ)`:
it sends `(z, t)` to `(((az + b) conj (cz + d) + a conj c t²) / N, t / N)`, where
`N = |cz + d|² + |c|² t²`.

-/
def poincareExtension (g : SL(2, ℂ)) : UpperHalfSpace3 where
  base := ((g 0 0 * p.base + g 0 1) * conj (g 1 0 * p.base + g 1 1) +
    g 0 0 * conj (g 1 0) * (p.height : ℂ) ^ 2) / (p.heightFactor g : ℂ)
  height := p.height / p.heightFactor g
  height_pos := div_pos p.height_pos (p.heightFactor_pos g)

end UpperHalfSpace3

end Canon

end
