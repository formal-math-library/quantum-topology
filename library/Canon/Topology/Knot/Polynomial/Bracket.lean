import Canon.Topology.Knot.Khovanov.BarNatan.Bracket
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Category
import Canon.Topology.Knot.Polynomial.Homfly
import Mathlib.RingTheory.LaurentSeries

open LaurentPolynomial Set

noncomputable section

namespace Khovanov

namespace PlaneDiagram

variable (D : PlaneDiagram)

/-- Aiston–Morton's unframed HOMFLY `P(D)`, normalised by `P(∅) = 1`: `δ P_L(v, z)` for a
non-empty diagram, `δ = (v⁻¹ - v) z⁻¹` (`v = C (T 1)`, `z = T 1`), so `P(O) = δ`.
See more: aiston-morton-idempotents-hecke, §2, prose.
See more: cdm-vassiliev-book, Exercises, Problem 39.
Catalogue: qt-def-framed-homfly-polynomial. -/
def unnormalizedHomfly : ℤ[T;T⁻¹][T;T⁻¹] :=
  if D.n = 0 then 1 else C (T (-1) - T 1) * T (-1) * D.homflyPolynomial

end PlaneDiagram

/-- `e^{a h} ∈ ℚ((h))`, the exponential series rescaled by `a`.
See more: bar-natan-vassiliev-invariants, §6.5, p. 48, prose, unnumbered.
Catalogue: qt-def-framed-homfly-polynomial-variant-normalization. -/
def expSeries (a : ℚ) : LaurentSeries ℚ :=
  HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.rescale a (PowerSeries.exp ℚ))

/-- `z = e^{h/2} - e^{-h/2} ∈ ℚ((h))`, Bar-Natan's skein coefficient.
See more: bar-natan-vassiliev-invariants, §6.5, p. 48, prose, unnumbered.
Catalogue: qt-def-framed-homfly-polynomial-variant-normalization. -/
def quantumZ : LaurentSeries ℚ := expSeries (1 / 2) - expSeries (-1 / 2)

/-- The specialisation `ℤ[v^{±1}, z^{±1}] → ℚ((h))`, `v ↦ e^{-Nh/2}`, `z ↦ e^{h/2} - e^{-h/2}`
(`v = C (T 1)`, `z = T 1`): the `gl(N)` point of the HOMFLY variables.
See more: bar-natan-vassiliev-invariants, §6.5, p. 48, prose, unnumbered.
Catalogue: qt-def-framed-homfly-polynomial-variant-normalization. -/
def homflySeriesHom (N : ℕ) : ℤ[T;T⁻¹][T;T⁻¹] →+* LaurentSeries ℚ :=
  eval₂ (eval₂ (Int.castRingHom _) (Units.mk0 (expSeries (-(N : ℚ) / 2)) fun h => by
      have h0 : (expSeries (-(N : ℚ) / 2)).coeff ((0 : ℕ) : ℤ) = (0 : LaurentSeries ℚ).coeff
          ((0 : ℕ) : ℤ) := by rw [h]
      rw [expSeries, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at h0
      norm_num [PowerSeries.coeff_exp] at h0))
    (Units.mk0 quantumZ fun h => by
      have h1 : quantumZ.coeff ((1 : ℕ) : ℤ) = (0 : LaurentSeries ℚ).coeff ((1 : ℕ) : ℤ) := by
        rw [h]
      rw [quantumZ, HahnSeries.coeff_sub, expSeries, expSeries,
        HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
        HahnSeries.coeff_zero] at h1
      norm_num [PowerSeries.coeff_exp] at h1)

/-- Bar-Natan's framing-dependent HOMFLY series `P^f(D) = e^{N ω(D) h/2} P(D)|_{gl(N)} ∈ ℚ((h))`
(`X(D)` at `x = 1`, `v = e^{-Nh/2}`, `z = e^{h/2} - e^{-h/2}`): `P^f₊ - P^f₋ = z P^f₀`, a positive
twist multiplies by `e^{Nh/2}`.
See more: bar-natan-vassiliev-invariants, §6.5, p. 48, prose, unnumbered.
Catalogue: qt-def-framed-homfly-polynomial-variant-normalization. -/
def PlaneDiagram.framedHomflySeries (N : ℕ) (D : PlaneDiagram) : LaurentSeries ℚ :=
  expSeries ((N : ℚ) / 2) ^ ((D.numPos : ℤ) - D.numNeg) * homflySeriesHom N D.unnormalizedHomfly

end Khovanov
