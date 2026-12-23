import Canon.RingTheory.HopfAlgebra.Ribbon.Star

namespace HopfAlgebra

open TensorProduct Coalgebra

variable {k : Type*} {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [StarRing k]
  [StarRing H] [StarModule k H]

/-- In a ribbon Hopf `*`-algebra the ribbon element is unitary, `v* = v⁻¹` (the first half of the
printed (3.6)), and the R-matrix is unitary, `R* = R⁻¹` (the printed (3.2)), where the `*` on
`H ⊗ H` is the source's flipped one of (3.1), `(ξ ⊗ η)* = η* ⊗ ξ*` (`tensorStar`).
The base is a commutative `*`-ring `k`; the source works over `ℂ`.
Catalogue: qt-def-ribbon-element. -/
theorem IsRibbonStar.inverse_eq_star {R : H ⊗[k] H} {v : H} (h : IsRibbonStar R v) :
    Ring.inverse v = star v ∧ Ring.inverse R = tensorStar R := by
  constructor
  · obtain ⟨u, hu⟩ := h.isRibbon.isUnit
    have h1 := h.star_mul_self
    rw [← hu] at h1 ⊢
    rw [Ring.inverse_unit]
    exact Units.inv_eq_of_mul_eq_one_left h1
  · obtain ⟨u, hu⟩ := h.isQuasitriangularStar.isQuasitriangular.isUnit
    have h1 := h.isQuasitriangularStar.tensorStar_mul_self
    rw [← hu] at h1 ⊢
    rw [Ring.inverse_unit]
    exact Units.inv_eq_of_mul_eq_one_left h1

/-- In a ribbon Hopf `*`-algebra `(H, R, v)`, `v ⊗ v` is central in `H ⊗ H`, `R₂₁ R` is a unit,
and `Δ(v) = (R₂₁ R)⁻¹ (v ⊗ v) = (v ⊗ v) (R₂₁ R)⁻¹`: the second half of the printed (3.6), with
`R₂₁ = R'` the flipped R-matrix. The module states the ribbon axiom multiplied out,
`Δ(v) R₂₁ R = v ⊗ v`; this lemma gives it in the printed form. The quasitriangular axioms are
the standard ones, which the source leaves to its reference [28]: `Δ^op(ξ) R = R Δ(ξ)`,
`(Δ ⊗ id)(R) = R₁₃ R₂₃`, `(id ⊗ Δ)(R) = R₁₃ R₁₂`; the Drinfeld element is `u = ∑ S(r²) r¹` for
`R = ∑ r¹ ⊗ r²`, as printed before (3.3), and `v² = u S(u)` as in (3.5). The `*` on `H ⊗ H` is
the source's flipped one of (3.1). The base is a commutative `*`-ring `k`; the source works over
`ℂ`.
Catalogue: qt-def-ribbon-element. -/
theorem IsRibbonStar.comul_eq_inverse_mul {R : H ⊗[k] H} {v : H} (h : IsRibbonStar R v) :
    (∀ x : H ⊗[k] H, Commute (v ⊗ₜ[k] v) x) ∧ IsUnit (TensorProduct.comm k H H R * R) ∧
      comul (R := k) v = Ring.inverse (TensorProduct.comm k H H R * R) * (v ⊗ₜ[k] v) ∧
      comul (R := k) v = (v ⊗ₜ[k] v) * Ring.inverse (TensorProduct.comm k H H R * R) := by
  have hc : ∀ x : H ⊗[k] H, Commute (v ⊗ₜ[k] v) x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact Commute.zero_right _
    | tmul a b =>
      change (v ⊗ₜ[k] v) * (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) * (v ⊗ₜ[k] v)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        (h.isRibbon.commute a).eq, (h.isRibbon.commute b).eq]
    | add x y hx hy => exact hx.add_right hy
  have hR := h.isQuasitriangularStar.isQuasitriangular.isUnit
  have hu : IsUnit (TensorProduct.comm k H H R * R) :=
    (hR.map (Algebra.TensorProduct.comm k H H)).mul hR
  have hr : comul (R := k) v = (v ⊗ₜ[k] v) * Ring.inverse (TensorProduct.comm k H H R * R) := by
    rw [← h.isRibbon.comul_mul, Ring.mul_inverse_cancel_right _ _ hu]
  exact ⟨hc, hu, by rw [hr, (hc _).eq], hr⟩

end HopfAlgebra
