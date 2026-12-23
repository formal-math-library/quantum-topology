/-
The HOMFLY polynomial of an algebraic link and the Hilbert schemes of its singularity.
-/
import Canon.Homfly.SeriesExpansion
import Canon.PlaneCurve.HilbertSeries
import Canon.PlaneCurve.SingularityLink
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# The HOMFLY polynomial of an algebraic link

The conjecture of Oblomkov and Shende, proved by Maulik: the HOMFLY polynomial of the link of a
plane curve singularity is, up to a monomial, the generating series of the Euler characteristics
of its punctual Hilbert schemes.
-/

open scoped Manifold
open LaurentPolynomial (T)

namespace PlaneCurve

/-- **The Oblomkov–Shende conjecture.** Let `f ∈ ℂ{x, y}` be reduced with `f(0) = 0`, let `μ` be
its Milnor number and `L` the oriented link of the singularity, `P` the HOMFLY invariant with
`a P(L₋) - a⁻¹ P(L₊) = (q - q⁻¹) P(L₀)` and the value `(a - a⁻¹)/(q - q⁻¹)` on the unknot,
expanded in `ℤ[a, a⁻¹]((q))`.  Then `P(L)` is `(a/q)^(μ-1)` times the series of the integrals of
`(1 - a²)^m` over the punctual Hilbert schemes, and also `(a/q)^(μ-1)` times the series of the
nested punctual Hilbert schemes.

Catalogue: qt-thm-w-oblomkovshende-conjecture-homfly-pt-polynomial-o
First proved or stated (we believe): Maulik (2012), Stable pairs and the HOMFLY polynomial. -/
theorem unreducedSeries_eq_hilbertSeries (f : convergentSeries)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) :
    (∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        IsSingularityLink f L) ∧
    ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
      IsSingularityLink f L →
        Homfly.unreducedSeries L = HahnSeries.single (1 - (milnorNumber f : ℤ))
            (T ((milnorNumber f : ℤ) - 1)) * hilbertSeries f ∧
        Homfly.unreducedSeries L = HahnSeries.single (1 - (milnorNumber f : ℤ))
            (T ((milnorNumber f : ℤ) - 1)) * nestedHilbertSeries f :=
  sorry

/-- **Maulik's theorem**, in the normalisation `a⁻¹ P(L₊) - a P(L₋) = (q - q⁻¹) P(L₀)`.  Let
`f ∈ ℂ{x, y}` be reduced with `f(0) = 0`, let `μ` be its Milnor number and `L` the oriented link of
the singularity.  The scheme `C^{[l ≤ l+m]}` is empty when `m` exceeds the multiplicity of `f`.
There is an invariant `P̄` with this skein relation and the value `1` on the unknot, and for each
such one, with `P = (a⁻¹ - a) P̄ / (q - q⁻¹)`, the invariant whose value on the unknot is
`(a⁻¹ - a)/(q - q⁻¹)`, we have in `ℤ[a, a⁻¹]((q))` that
`P(L) = (-a/q)^(μ-1) ∑ q^(2l) (-a²)^m χ(C^{[l ≤ l+m]})`.  In that ring `q - q⁻¹` is invertible,
with inverse `-q (1 + q² + ⋯)`, so the equation is written multiplied by it.

Catalogue: qt-thm-w-maulik-s-theorem-oblomkovshende-conjecture-for-a
First proved or stated (we believe): Maulik (2012), Stable pairs and the HOMFLY polynomial. -/
theorem homfly_eq_nestedHilbertSeries (f : convergentSeries)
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
                nestedHilbertSeries f) :=
  sorry

end PlaneCurve
