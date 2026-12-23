import Canon.Topology.Knot.ColoredJones.Habiro.VCompatible

noncomputable section

universe u

namespace QuantumSl2.VCompatibleSanity

open PowerSeries QuantumSl2 BottomTangleDiagram

/-- `v = e^{h/2}` is not `1`: its coefficient of `h` is `1/2`. -/
theorem vUnit_ne_one : (vUnit : ℚ⟦X⟧) ≠ 1 := by
  intro h
  have h1 := congrArg (coeff 1) h
  change coeff 1 (rescale (1 / 2 : ℚ) (exp ℚ)) = coeff 1 (1 : ℚ⟦X⟧) at h1
  simp [coeff_rescale, coeff_exp, coeff_one] at h1

/-- Through `T ↦ 1` the unit `T` goes to `1`, while `e^{h/2} ≠ 1`, so
the action of `ℤ[T^{±1}]` that the colored Jones polynomial accepts is not the source's (not proved here).
Catalogue: qt-not-colored-jones-polynomial-extended-multilinearly-over-the-rep. -/
theorem not_vCompatible_bad :
    letI : Algebra (LaurentPolynomial ℤ) ℚ⟦X⟧ :=
      (LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟦X⟧) 1).toAlgebra
    ¬ VCompatible (LaurentPolynomial ℤ) ℚ⟦X⟧ (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit := by
  intro h
  have hv := h.map_v
  rw [IsUnit.unit_spec, Algebra.algebraMap_self, RingHom.id_apply] at hv
  change LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟦X⟧) 1 (LaurentPolynomial.T 1) = _ at hv
  rw [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one] at hv
  exact vUnit_ne_one hv.symm

/-- Sound object: `ℤ[T^{±1}]` acting on `ℚ[[h]]` through the source's `T ↦ v = e^{h/2}`. `T` goes to `v¹ = e^{h/2}`, which is `v` read in `ℚ[[h]]`.
Catalogue: qt-not-colored-jones-polynomial-extended-multilinearly-over-the-rep. -/
theorem vCompatible_laurent :
    letI : Algebra (LaurentPolynomial ℤ) ℚ⟦X⟧ :=
      (LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟦X⟧) vUnit).toAlgebra
    VCompatible (LaurentPolynomial ℤ) ℚ⟦X⟧ (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit := by
  let _ : Algebra (LaurentPolynomial ℤ) ℚ⟦X⟧ :=
    (LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟦X⟧) vUnit).toAlgebra
  refine ⟨?_⟩
  rw [IsUnit.unit_spec, Algebra.algebraMap_self, RingHom.id_apply]
  change LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟦X⟧) vUnit (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.eval₂_T, zpow_one]

end QuantumSl2.VCompatibleSanity

end
