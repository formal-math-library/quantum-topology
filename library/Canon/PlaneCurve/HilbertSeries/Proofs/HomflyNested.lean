/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlaneCurve.Multiplicity
import Canon.PlaneCurve.HilbertSeries.Proofs.NegatedVariable
import Canon.PlaneCurve.OblomkovShende.Proofs

/-!
# Proof of Maulik's theorem with `q - q⁻¹` in the skein relation

## Main result

* `PlaneCurve.homfly_eq_nestedHilbertSeries_proved`
-/

open scoped Manifold
open LaurentPolynomial (T)

namespace PlaneCurve

/-- **Maulik's theorem**, in the normalisation `a⁻¹ P(L₊) - a P(L₋) = (q - q⁻¹) P(L₀)`, proved.

Route: the link and the series identity are `oblomkovShende_maulik_proved`, by induction through
blow-ups as in Maulik's paper.  Departures: there are no framed stable pairs, so neither their
comparison with Hilbert schemes nor wall-crossing at a flop nor the topological vertex for nodes is
used: a blow-up acts by the twist theorem for lattices of a Weierstrass polynomial
(`schurSeries_twistPoly`); in place of coloured invariants of cables stand pairings with smooth
branches (`evalSeries_mul_staircase`) and the satellite of the braid of the roots
(`ev_closure_satellite`).  The sign of the skein parameter is changed by `a ↦ -a`
(`isHomflyPolynomial_negA_reducedSeries`, `homfly_identity_of_unreduced`), with uniqueness
`Homfly.IsHomflyPolynomial.ext`; the bound of `m` by the multiplicity, stated in the sources without
proof, is `nestedPairs_eq_empty_of_order_lt`.

Catalogue: qt-thm-w-maulik-s-theorem-oblomkovshende-conjecture-for-a -/
theorem homfly_eq_nestedHilbertSeries_proved (f : convergentSeries)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) :
    (∀ l m : ℕ, (f : MvPowerSeries (Fin 2) ℂ).order < m → nestedPairs f l m = ∅) ∧
    (∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        IsSingularityLink f L) ∧
    (∃ P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
          LaurentSeries (LaurentPolynomial ℤ),
        Homfly.IsHomflyPolynomial
          (Units.mk (HahnSeries.C (T (-1))) (HahnSeries.C (T 1))
            (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp)
            (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp))
          (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) P) ∧
    ∀ P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
        LaurentSeries (LaurentPolynomial ℤ),
      Homfly.IsHomflyPolynomial
        (Units.mk (HahnSeries.C (T (-1))) (HahnSeries.C (T 1))
          (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp)
          (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp))
        (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) P →
      ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        IsSingularityLink f L →
          HahnSeries.C (T (-1) - T 1) * P n L =
            (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) *
              (HahnSeries.single (1 - (milnorNumber f : ℤ))
                  (((((milnorNumber f : ℤ) - 1).negOnePow : ℤ) : LaurentPolynomial ℤ) *
                    T ((milnorNumber f : ℤ) - 1)) *
                nestedHilbertSeries f) := by
  obtain ⟨-, ⟨k, L₀, hL₀, -⟩, -, -, hser⟩ := oblomkovShende_maulik_proved f hf0 hf
  exact ⟨fun _ _ h => nestedPairs_eq_empty_of_order_lt h, ⟨k, L₀, hL₀⟩,
    ⟨_, isHomflyPolynomial_negA_reducedSeries⟩,
    fun P hP n L hL => homfly_identity_of_unreduced hP (hser n L hL)⟩

end PlaneCurve
