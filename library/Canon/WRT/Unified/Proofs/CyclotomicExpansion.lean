import Canon.Bridge.Proofs.WRT.HomologySphereValues
import Canon.Bridge.Proofs.WRT.LinkPresentation
import Canon.WRT.Unified.Statements

/-!
# The cyclotomic expansion of the Ohtsuki series: proof

The Ohtsuki series and its cyclotomic expansion come from the unified invariant.

## Main results

* `WRT.exists_cyclotomic_expansion_of_isOhtsukiSeries_proved`
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u

namespace WRT

/-- Habiro's cyclotomic expansion of the Ohtsuki series.

Route: as in Habiro's introduction. A homology sphere is surgery on a framed link
(`Kirby.exists_isSurgery_of_isIntegralHomologySphere`) and has a unified invariant
(`Canon.ClosedOrientedManifold.exists_isUnifiedWRTInvariant_of_singleValued`). This is a sum of
Laurent polynomials times the products `(1 - q) ⋯ (1 - qⁿ)`, its expansion at `q = 1` is the
Ohtsuki series, and its value at a root of order `r` keeps the first `r` terms
(`Canon.QuantumInvariant.exists_cyclotomicExpansion_proved`); the values are carried over by
`WRT.exists_isOhtsukiSeries_and_expansion`. -/
theorem exists_cyclotomic_expansion_of_isOhtsukiSeries_proved (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    (∃ x : PowerSeries ℤ, IsOhtsukiSeries M o x) ∧
      ∀ x : PowerSeries ℤ, IsOhtsukiSeries M o x →
        ∃ (q : (PowerSeries ℚ)ˣ) (l l' : ℕ → ℤ[T;T⁻¹]),
          (q : PowerSeries ℚ) = 1 + PowerSeries.X ∧ l ≠ l' ∧
          ∀ c : ℕ → ℤ[T;T⁻¹], c = l ∨ c = l' →
            (∀ N : ℕ, PowerSeries.X ^ N ∣ PowerSeries.map (Int.castRingHom ℚ) x -
              ∑ n ∈ Finset.range N,
                LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) q (c n) *
                  ∏ i ∈ Finset.range n, ((q : PowerSeries ℚ) ^ (i + 1) - 1)) ∧
            ∀ ζ A : ℂˣ, IsOfFinOrder ζ → (A : ℂ) ^ 4 = (ζ : ℂ) →
              IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
                ∀ t : ℂ, IsValue (orderOf ζ) A M o t ↔
                  t = ∑ n ∈ Finset.range (orderOf ζ),
                    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ (c n) *
                      ∏ i ∈ Finset.range n, ((ζ : ℂ) ^ (i + 1) - 1) :=
  exists_isOhtsukiSeries_and_expansion
    (fun _ _ hr hA => exists_isSurgery_and_isWRTInvariant_of_isLinkValue hr hA)
    Kirby.exists_isSurgery_of_isIntegralHomologySphere o hM

end WRT
