import Canon.Skein.Cluster.FockGoncharov.PositiveSpace.Sanity
import Canon.Skein.Cluster.FockGoncharov.PositiveSpace.Widening.LaurentSemifield

namespace PositiveSpaceSanity

/-- `ℝ_{>0}((ε))` is closed under inverse: the leading coefficient of `f⁻¹` is `(lead f)⁻¹ > 0`.
With `add_mem_positiveLaurentSeries` and
`mul_mem_positiveLaurentSeries` it is closed under the operations of a semifield.
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
theorem inv_mem_positiveLaurentSeries {f : HahnSeries ℤ ℝ}
    (hf : f ∈ HahnSeries.positiveLaurentSeries) :
    f⁻¹ ∈ HahnSeries.positiveLaurentSeries := by
  have hf' : (0 : ℝ) < f.leadingCoeff := hf
  have h0 : f ≠ 0 := HahnSeries.leadingCoeff_ne_zero.1 (ne_of_gt hf')
  have e : f.leadingCoeff * f⁻¹.leadingCoeff = 1 := by
    rw [← HahnSeries.leadingCoeff_mul, mul_inv_cancel₀ h0, HahnSeries.leadingCoeff_one]
  show (0 : ℝ) < f⁻¹.leadingCoeff
  rw [eq_inv_of_mul_eq_one_right e]
  exact inv_pos.mpr hf'

/-- `−deg : ℝ_{>0}((ε)) → ℤ^t` is a homomorphism of semifields: it preserves the `+`, `×` and `1`
of the semifield `ℝ_{>0}((ε))` (`HahnSeries.positiveLaurentSeries.instCoefficientSemifield`).
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
theorem tropicalValuation_semifieldHom :
    (∀ f g : HahnSeries.positiveLaurentSeries,
      HahnSeries.tropicalValuation (f + g) =
        HahnSeries.tropicalValuation f + HahnSeries.tropicalValuation g) ∧
    (∀ f g : HahnSeries.positiveLaurentSeries,
      HahnSeries.tropicalValuation (f * g) =
        HahnSeries.tropicalValuation f * HahnSeries.tropicalValuation g) ∧
    HahnSeries.tropicalValuation 1 = 1 :=
  ⟨tropicalValuation_add, tropicalValuation_mul, tropicalValuation_one⟩

end PositiveSpaceSanity
