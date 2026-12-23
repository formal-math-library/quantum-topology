import Canon.Published2.LocalCoefficients.LocalSystem
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.DFinsupp.Defs

/-!
# Singular chains with local coefficients

Let `L` be a system of local coefficients on a space `X`.  A singular chain with coefficients in `L`
is a finite formal sum of singular simplices `σ` of `X`, each with a coefficient in the fibre of `L`
over the vertex `0` of `σ`.

## Main definition

* `Published2.LocalCoefficients.Chain L n`: the singular `n`-chains with coefficients in `L`.
-/

universe u v w

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The module `S_n(X; L)` of **singular chains with local coefficients**, for a system `L` of
local coefficients on `X`.  An `n`-chain is a finite formal sum `∑ aᵢ σᵢ` of singular simplices
`σᵢ : Δⁿ → X`, where the coefficient `aᵢ` lies in the fibre of `L` over the point `σᵢ(e₀)`, the
image of the vertex `e₀ = (1, 0, …, 0)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.116.
See more: Kwasik and Sun, Local Coefficients Revisited, arXiv:1801.01148, §2, (1); Friedman, Singular
intersection homology (2019 manuscript)
See more: standard textbooks -/
abbrev Chain (n : ℕ) : Type (max u w) :=
  Π₀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩

end Published2.LocalCoefficients
