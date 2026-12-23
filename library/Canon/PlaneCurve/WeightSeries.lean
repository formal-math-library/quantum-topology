/-
The generating series of the weight polynomials of nested punctual Hilbert schemes.
-/
import Canon.Algebra.Module.GradedModule.WeightPolynomial
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Projective
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.PlaneCurve.Truncation
import Canon.PlaneCurve.NestedHilbert
import Mathlib.RingTheory.LaurentSeries

/-!
# Weight series of nested punctual Hilbert schemes

The nested punctual Hilbert schemes of a plane curve germ are projective, so their compactly
supported cohomology is their cohomology, with Deligne's weight filtration.  Oblomkov, Rasmussen
and Shende form from their weight polynomials the series
`(a/q)^(μ-1) ∑ q^(2l) a^(2m) t^(m²) 𝔴(C^{[l ≤ l+m]})(t)`, `μ` the Milnor number.

## Main definitions

* `PlaneCurve.nestedWeightFiltration f l m i`: the weight filtration on `H^i(C^{[l ≤ l+m]}; ℚ)`.
* `PlaneCurve.nestedWeightSeries f`: this series, over `ℤ[a, a⁻¹][t, t⁻¹]`.
-/

open LaurentPolynomial (T C)

namespace PlaneCurve

/-- Deligne's weight filtration on `H^i(C^{[l ≤ l+m]}; ℚ)`, the nested punctual Hilbert scheme
being a projective variety inside a product of two Grassmannians of `R/𝔪^(l+m)`.

See more: ors-hilbert-scheme-plane p.3 -/
noncomputable def nestedWeightFiltration (f : convergentSeries) (l m i : ℕ) :
    IncreasingFiltration ℚ
      (AlgebraicTopology.singularCohomologyB ℚ (nestedHilbertSpace f l m) ℚ i) :=
  haveI := finite_truncation f (l + m)
  Module.Grassmannian.weightFiltration (nestedHilbertSpace f l m)
    (FurtherNotions.ComplexVariety.ofPair (isZariskiClosedPair_nestedHilbertImage le_rfl)) i

/-- The sum `∑ q^(2l) a^(2m) t^(m²) 𝔴(C^{[l ≤ l+m]})(t)` over the nested punctual Hilbert schemes
of the germ of `f = 0`, the weight polynomials taken for the filtrations `W l m i`. -/
noncomputable def nestedWeightSum (f : convergentSeries)
    (W : ∀ l m i : ℕ, IncreasingFiltration ℚ
      (AlgebraicTopology.singularCohomologyB ℚ (nestedHilbertSpace f l m) ℚ i)) :
    LaurentSeries (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  HahnSeries.ofPowerSeries ℤ (LaurentPolynomial (LaurentPolynomial ℤ)) (PowerSeries.mk fun n =>
    if Even n then
      ∑ᶠ m : ℕ, C (T (2 * m : ℤ)) * T ((m : ℤ) ^ 2) *
        AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom (LaurentPolynomial ℤ))
          (IncreasingFiltration.weightPolynomial (W (n / 2) m))
    else 0)

/-- The Hilbert scheme side of the conjecture of Oblomkov, Rasmussen and Shende for the germ of
`f = 0` with Milnor number `μ`: the series
`(a/q)^(μ-1) ∑ q^(2l) a^(2m) t^(m²) 𝔴(C^{[l ≤ l+m]})(t)`, the weight polynomials those of Deligne's
weight filtration.

See more: ors-hilbert-scheme-plane p.3
Convention: cohomology stands for compactly supported cohomology, the same for these projective varieties; for each `l` only finitely many `m` give a non-empty scheme. -/
noncomputable def nestedWeightSeries (f : convergentSeries) :
    LaurentSeries (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  HahnSeries.single (1 - (milnorNumber f : ℤ)) (C (T ((milnorNumber f : ℤ) - 1))) *
    nestedWeightSum f (nestedWeightFiltration f)

end PlaneCurve
