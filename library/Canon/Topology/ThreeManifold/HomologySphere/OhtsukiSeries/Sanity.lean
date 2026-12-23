import Canon.Topology.ThreeManifold.HomologySphere.OhtsukiSeries

open scoped Manifold ContDiff

noncomputable section

open LaurentPolynomial PowerSeries

namespace ColoredJones

/-- `-1 ∈ ℤˣ` has order `2`. -/
theorem orderOf_neg_one_units_int : orderOf (-1 : ℤˣ) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

/-- Trefoil (`c = 1 + x`), `F = 1 + h` (`J = q`), `ξ = 1`: `P_1 = Δ(t)³ = (1 + α²)³`, the
exponent being `2k + 1`. -/
theorem alexanderNumerator_trefoil_one :
    alexanderNumerator (1 : ℤˣ) (1 + Polynomial.X) (1 + MvPowerSeries.X 0) 1 =
      (1 + X) ^ 3 := by
  have hc : PowerSeries.mk (fun j => MvPowerSeries.coeff
      (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 j) (1 + MvPowerSeries.X 0 : MvPowerSeries
        (Fin 2) ℤ)) = 1 := by
    ext j
    rcases j with _ | j
    · simp [MvPowerSeries.coeff_one, MvPowerSeries.coeff_X]
    · simp [MvPowerSeries.coeff_one, MvPowerSeries.coeff_X, Finsupp.ext_iff, Fin.forall_fin_two]
  rw [alexanderNumerator, hc, mul_one, orderOf_one, alexanderAlphaSq]
  simp [Polynomial.dickson_one]

/-- Trefoil at `ξ = -1` (`r = 2`), `F = 1`, `k = 0`: `P_0 = Δ(t²) = t² - 1 + t⁻² = 1 + 4α² + α⁴`. -/
theorem alexanderNumerator_trefoil_neg_one :
    alexanderNumerator (-1 : ℤˣ) (1 + Polynomial.X) 1 0 = 1 + 4 * X + X ^ 2 := by
  have hc : PowerSeries.mk (fun j => MvPowerSeries.coeff
      (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 j) (1 : MvPowerSeries (Fin 2) ℤ)) = 1 := by
    ext j
    rcases j with _ | j
    · simp [MvPowerSeries.coeff_one]
    · simp [MvPowerSeries.coeff_one]
  have hp : Polynomial.map (Int.castRingHom ℤ) (alexanderAlphaSq (1 + Polynomial.X) 2) =
      1 + Polynomial.C 4 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _, Polynomial.map_id]
    simp only [alexanderAlphaSq, Polynomial.dickson_two, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.X_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.natCast_comp, Polynomial.ofNat_comp]
    have h4 : (Polynomial.C 4 : Polynomial ℤ) = 4 := rfl
    rw [h4, map_one]
    ring
  rw [alexanderNumerator, hc, mul_one, orderOf_neg_one_units_int, hp, pow_one, Polynomial.coe_add,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, map_ofNat]

/-- The unknot (`c = 1`, `Δ = 1`) contributes no Alexander factor: `P_k` is the coefficient of
`(q - ξ)^k` itself. -/
theorem alexanderAlphaSq_unknot (r : ℕ) : alexanderAlphaSq 1 r = 1 :=
  Polynomial.one_comp

end ColoredJones
