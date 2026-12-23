import Canon.Topology.ThreeManifold.HomologySphere.UnifiedWRT
import Canon.Topology.Knot.VolumeConjecture.MelvinMorton
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Polynomial.Dickson

noncomputable section

open LaurentPolynomial PowerSeries
open scoped Manifold

namespace ColoredJones

variable {R : Type*} [CommRing R]

/-- `Δ_K(t^r)` as a polynomial in `α² = t + t⁻¹ - 2`, for `Δ_K(t) = c(t + t⁻¹ - 2)`:
`c(D_r(α² + 2) - 2)`, `D_r` the Dickson polynomial with `D_r(t + t⁻¹) = t^r + t^{-r}` (Mathlib's `dickson 1 1 r`), so that `D_r(α² + 2) - 2 = t^r + t^{-r} - 2`.
See more: habiro-unified-wrt, Conjecture 7.4, unnumbered definition preceding the statement.
Catalogue: qt-def-the-coefficients-p-k-k-t. -/
def alexanderAlphaSq (c : Polynomial ℤ) (r : ℕ) : Polynomial ℤ :=
  c.comp ((Polynomial.dickson 1 (1 : ℤ) r).comp (Polynomial.X + 2) - 2)

/-- Habiro's `P_{K,ζ,k}(t) ∈ ℤ[ζ][[α²]]` at `ξ = ζ`, `r = ord ξ`: for `F = γ_ζ(J_K)`, the expansion of
the unified invariant of the knot at `q = ζ`, and `Δ_K(t) = c(t + t⁻¹ - 2)`, the numerator in
`γ_ζ(J_K) = Σ_k P_{K,ζ,k}(t) / Δ_K(t^r)^{2k+1} (q - ζ)^k`, i.e. `Δ_K(t^r)^{2k+1}` times the
coefficient of `(q - ζ)^k` in `F`, a power series in `α²`. Stated for any `ξ : Rˣ`.
See more: habiro-unified-wrt, Conjecture 7.4, unnumbered definition preceding the statement.
Catalogue: qt-def-the-coefficients-p-k-k-t. -/
def alexanderNumerator (ξ : Rˣ) (c : Polynomial ℤ) (F : MvPowerSeries (Fin 2) R) (k : ℕ) :
    R⟦X⟧ :=
  ((Polynomial.map (Int.castRingHom R) (alexanderAlphaSq c (orderOf ξ)) : Polynomial R) :
      R⟦X⟧) ^ (2 * k + 1) *
    PowerSeries.mk fun j => MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) F

end ColoredJones
