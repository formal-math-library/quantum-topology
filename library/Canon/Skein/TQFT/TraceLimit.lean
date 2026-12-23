import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open MeasureTheory Real

namespace Kauffman

variable {V E : Type*} (leg : V → Fin 3 → E)

/-- The domain `U_G` of admissible edge-weightings of the trivalent graph `G` with half-edge
incidence `leg`. It consists of the functions `τ : E(G) → ℝ` with `0 ≤ τ_e ≤ 1` on every edge
such that, at every vertex whose three half-edges carry the edges `i, j, k`,
`τ_i + τ_j + τ_k ≤ 2` and the triangle inequalities `τ_i ≤ τ_j + τ_k`, `τ_j ≤ τ_k + τ_i`,
`τ_k ≤ τ_i + τ_j` hold. It is the continuum limit `σ / (p_n / 2)` of the admissible colourings
`σ` of formula (6).
See more: marche-sqrt-minus-one, §5.1, p. 14, prose (introducing the Riemann-sum limit).
Catalogue: qt-def-domain-u-g-of-admissible-edge-weightings. -/
def admissibleEdgeWeightings : Set (E → ℝ) :=
  {τ | (∀ e, τ e ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v,
    τ (leg v 0) + τ (leg v 1) + τ (leg v 2) ≤ 2 ∧
    τ (leg v 0) ≤ τ (leg v 1) + τ (leg v 2) ∧
    τ (leg v 1) ≤ τ (leg v 2) + τ (leg v 0) ∧
    τ (leg v 2) ≤ τ (leg v 0) + τ (leg v 1)}

/-- The measure `dτ` on `U_G`: Lebesgue measure on `ℝ^{E(G)}` restricted to
`admissibleEdgeWeightings leg`, not normalised to total mass one.
See more: marche-sqrt-minus-one, §5.1, p. 14, prose (introducing the Riemann-sum limit).
Catalogue: qt-def-domain-u-g-of-admissible-edge-weightings. -/
def edgeWeightingMeasure [Fintype E] : Measure (E → ℝ) :=
  volume.restrict (admissibleEdgeWeightings leg)

/-- The integrand `F_μ` of Proposition 5.2, with the limit `a/b` as `q`, Marché's perturbation
`ζ` as `c`, the multiplicity `m_e` that `γ` assigns to the edge `e`, and an integer
representative `μ` of a class of `Λ_B`:
`F_μ(τ) = ∏_e (−2 cos(2π (a/b)(μ_e + 1) + π ζ τ_e))^{m_e}`, a real function on `ℝ^{E(G)}`.
It is the limit of the summand of formula (6) at `θ_n = a/b + ζ/p_n`, `σ = μ + B ν`,
`σ_e ≈ τ_e p_n / 2`.
See more: marche-sqrt-minus-one, §5.1, p. 14, prose (just before Proposition 5.2).
Catalogue: qt-not-integrand-function-f-and-edge-count-d-g. -/
def traceLimitIntegrand [Fintype E] (q c : ℚ) (m : E → ℕ) (μ : E → ℤ) (τ : E → ℝ) : ℝ :=
  ∏ e, (-2 * cos (2 * π * q * ((μ e : ℝ) + 1) + π * c * τ e)) ^ m e

end Kauffman
