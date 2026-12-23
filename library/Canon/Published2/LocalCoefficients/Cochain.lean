import Canon.Published2.LocalCoefficients.LocalSystem
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Singular cochains with local coefficients

Let `L` be a system of local coefficients on a space `X`.  A singular cochain with coefficients in
`L` gives every singular simplex of `X` a value in the fibre of `L` over the vertex `0` of the
simplex.

## Main definition

* `Published2.LocalCoefficients.Cochain L n`: the singular `n`-cochains with coefficients in `L`.
-/

universe u v w

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The module `S^n(X; L)` of **singular cochains with local coefficients**, for a system `L` of
local coefficients on `X`.  An `n`-cochain `c` gives every singular simplex `σ : Δⁿ → X` a value
`c σ` in the fibre of `L` over `σ(e₀)`, the image of the vertex `e₀ = (1, 0, …, 0)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.117.
See more: Kwasik and Sun, Local Coefficients Revisited, arXiv:1801.01148, §2, (2) -/
abbrev Cochain (n : ℕ) : Type (max u w) :=
  ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩

end Published2.LocalCoefficients
