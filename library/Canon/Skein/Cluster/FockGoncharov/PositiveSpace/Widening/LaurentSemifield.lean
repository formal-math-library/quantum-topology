import Canon.Skein.Cluster.FockGoncharov.PositiveSpace
import Mathlib.RingTheory.HahnSeries.Summable

noncomputable section

/-- The semifield `ℝ_{>0}((ε))`: `+`, `×`, `1` and inverses are those of the field of real Laurent
series `HahnSeries ℤ ℝ`; the set is closed under them (under `×` and inverses the leading
coefficients multiply or invert; under `+` the leading coefficient is that of the summand of lower
order, or the sum of both).
See more: fock-goncharov-cluster-ensembles, §1.1.
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
instance HahnSeries.positiveLaurentSeries.instCoefficientSemifield :
    ClusterAlgebra.CoefficientSemifield HahnSeries.positiveLaurentSeries where
  mul f g := ⟨f.1 * g.1, by
    change (0 : ℝ) < (f.1 * g.1).leadingCoeff
    rw [HahnSeries.leadingCoeff_mul]
    exact mul_pos f.2 g.2⟩
  one := ⟨1, by
    change (0 : ℝ) < (1 : HahnSeries ℤ ℝ).leadingCoeff
    rw [HahnSeries.leadingCoeff_one]
    exact one_pos⟩
  inv f := ⟨f.1⁻¹, by
    have hf : (0 : ℝ) < f.1.leadingCoeff := f.2
    have e : f.1.leadingCoeff * f.1⁻¹.leadingCoeff = 1 := by
      rw [← HahnSeries.leadingCoeff_mul,
        mul_inv_cancel₀ (HahnSeries.leadingCoeff_ne_zero.1 hf.ne'), HahnSeries.leadingCoeff_one]
    change (0 : ℝ) < f.1⁻¹.leadingCoeff
    rw [eq_inv_of_mul_eq_one_right e]
    exact inv_pos.mpr hf⟩
  add f g := ⟨f.1 + g.1, by
    have hf : (0 : ℝ) < f.1.leadingCoeff := f.2
    have hg : (0 : ℝ) < g.1.leadingCoeff := g.2
    have hf0 : f.1 ≠ 0 := HahnSeries.leadingCoeff_ne_zero.1 hf.ne'
    have hg0 : g.1 ≠ 0 := HahnSeries.leadingCoeff_ne_zero.1 hg.ne'
    change (0 : ℝ) < (f.1 + g.1).leadingCoeff
    rcases lt_trichotomy f.1.orderTop g.1.orderTop with h | h | h
    · rw [HahnSeries.leadingCoeff_add_eq_left h]
      exact hf
    · have ho : f.1.order = g.1.order := by
        have h' := h
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf0,
          ← HahnSeries.order_eq_orderTop_of_ne_zero hg0] at h'
        exact WithTop.coe_inj.mp h'
      have hpos : 0 < (f.1 + g.1).coeff f.1.order := by
        rw [HahnSeries.coeff_add, ← HahnSeries.leadingCoeff_eq, ho, ← HahnSeries.leadingCoeff_eq]
        exact add_pos hf hg
      have hne : f.1 + g.1 ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hpos.ne'
      have hmin := HahnSeries.min_order_le_order_add hne
      rw [← ho, min_self] at hmin
      have hord : (f.1 + g.1).order = f.1.order :=
        le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hpos.ne') hmin
      rw [HahnSeries.leadingCoeff_eq, hord]
      exact hpos
    · rw [HahnSeries.leadingCoeff_add_eq_right h]
      exact hg⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a :=
    Subtype.ext (inv_mul_cancel₀ (HahnSeries.leadingCoeff_ne_zero.1 (ne_of_gt a.2)))
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  add_mul a b c := Subtype.ext (add_mul a.1 b.1 c.1)
