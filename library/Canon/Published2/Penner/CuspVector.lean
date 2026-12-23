import Canon.Published2.Penner.Horocycle
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The vectors of the horocycles at a cusp

Around a cusp of a hyperbolic surface there is one horocycle of each length. Its lifts to the
hyperbolic plane are the horocycles of certain vectors of the real plane.

## Main definitions

* `Published2.Penner.cuspVector g h`: the vector of the horocycle of length `h` at the cusp with the
  coordinate `g`.
-/

namespace Published2.Penner

open Matrix

/-- The vector of the real plane whose horocycle covers the horocycle of length `h` at a cusp of a
hyperbolic surface `ℍ / Γ`. The cusp is given by a coordinate `g`: a matrix of determinant one for
which `g * !![1, 1; 0, 1] * g⁻¹` generates, up to sign, the stabiliser of the ideal point `g ∞` in
`Γ`. In this coordinate the horocycle is the line of height `1 / h`, and its vector is the image
under `g` of the vector `(1 / √h, 0)` of this line.

See more: penner-cell-decomposition-compactification p.7
See more: roger-yang-skein-algebra-arcs p.14
Convention: a decoration is given by the lengths of its horocycles, as in Roger and Yang; the vector is determined up to sign; a length that is not positive gives the zero vector. -/
noncomputable def cuspVector (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h : ℝ) : Fin 2 → ℝ :=
  (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1 / √h, 0]

end Published2.Penner
