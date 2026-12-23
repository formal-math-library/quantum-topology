import Canon.Topology.Knot.Khovanov.GradedRing

namespace Khovanov

namespace GroundRing

/-- Mathlib's `ℤ`-algebra equivalence `MvPolynomial Unit ℤ ≃ₐ[ℤ] ℤ[X]` (formerly named
`MvPolynomial.pUnitAlgEquiv ℤ`) sends the variable `c` of `GroundRing` to the variable `X` of the
polynomial ring `ℤ[X]`. The source takes its ground ring to be the ring `ℤ[c]` of polynomials in
`c` with integer coefficients.
See more: Khovanov, A categorification of the Jones polynomial, §2.1, unnumbered. -/
theorem uniqueAlgEquiv_c : MvPolynomial.uniqueAlgEquiv ℤ Unit c = Polynomial.X := by
  simp [c]

/-- The inverse of Mathlib's `ℤ`-algebra equivalence `MvPolynomial Unit ℤ ≃ₐ[ℤ] ℤ[X]` sends the variable `X` of `ℤ[X]` to the variable `c` of
`GroundRing`, matching the source's ground ring `ℤ[c]`.
See more: Khovanov, A categorification of the Jones polynomial, §2.1, unnumbered. -/
theorem uniqueAlgEquiv_symm_X : (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm Polynomial.X = c := by
  rw [← uniqueAlgEquiv_c, AlgEquiv.symm_apply_apply]

/-- `GroundRing` is the printed ring `ℤ[c]`: there is a `ℤ`-algebra equivalence
`GroundRing ≃ₐ[ℤ] ℤ[X]` that sends `c` to `X` and whose inverse sends `X` to `c`. This matches
the source's definition of its ground ring as the polynomial ring `ℤ[c]`.
See more: Khovanov, A categorification of the Jones polynomial, §2.1, unnumbered. -/
theorem exists_algEquiv_polynomial :
    ∃ e : GroundRing ≃ₐ[ℤ] Polynomial ℤ, e c = Polynomial.X ∧ e.symm Polynomial.X = c :=
  ⟨MvPolynomial.uniqueAlgEquiv ℤ Unit, uniqueAlgEquiv_c, uniqueAlgEquiv_symm_X⟩

/-- A `ℤ`-algebra equivalence `GroundRing ≃ₐ[ℤ] ℤ[X]` sends `c` to `X` if and only if it is
Mathlib's equivalence `MvPolynomial.uniqueAlgEquiv ℤ Unit`: the identification of `GroundRing` with the source's ring
`ℤ[c]` of integer polynomials in `c` by `c ↦ X` is unique.
See more: Khovanov, A categorification of the Jones polynomial, §2.1, unnumbered. -/
theorem algEquiv_c_eq_X_iff (e : GroundRing ≃ₐ[ℤ] Polynomial ℤ) :
    e c = Polynomial.X ↔ e = MvPolynomial.uniqueAlgEquiv ℤ Unit := by
  constructor
  · intro h
    refine AlgEquiv.coe_toAlgHom_injective (MvPolynomial.algHom_ext fun i => ?_)
    cases i
    exact h.trans uniqueAlgEquiv_c.symm
  · rintro rfl
    exact uniqueAlgEquiv_c

end GroundRing

end Khovanov
