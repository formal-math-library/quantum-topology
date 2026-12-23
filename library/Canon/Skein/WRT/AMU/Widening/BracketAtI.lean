import Canon.Skein.WRT.AMU

namespace TorusBracketWidening

/-- The source's ring fails here: no ring isomorphism `ℂ ≃ ℤ[T;T⁻¹]` sends `i` to `T`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem not_exists_ringEquiv_laurent_I :
    ¬∃ e : ℂ ≃+* LaurentPolynomial ℤ, e Complex.I = LaurentPolynomial.T 1 := by
  rintro ⟨e, he⟩
  have h4 : e (Complex.I ^ 4) = e 1 := by rw [Complex.I_pow_four]
  rw [map_pow, map_one, he, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_zero] at h4
  have h := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 0) h4
  simp only [LaurentPolynomial.T_apply] at h
  norm_num at h

end TorusBracketWidening
