import Canon.RepresentationTheory.GeometricLanglands.Setting

namespace GeometricLanglands

/-- `(ℂ, ℂ)` is an admissible pair of base and coefficient fields. -/
theorem isGlobalCoefficientPair_complex : IsGlobalCoefficientPair ℂ ℂ :=
  Or.inl ⟨⟨RingEquiv.refl ℂ⟩, ⟨RingEquiv.refl ℂ⟩⟩

/-- `(ℚ, ℚ)` is not an admissible pair: `ℚ` is neither `ℂ` nor of positive characteristic. -/
theorem not_isGlobalCoefficientPair_rat : ¬ IsGlobalCoefficientPair ℚ ℚ := by
  rintro (⟨⟨e⟩, -⟩ | ⟨p, ℓ, _, hp, -, hc, -, -⟩)
  · have h := congrArg e.symm Complex.I_sq
    rw [map_pow, map_neg, map_one] at h
    nlinarith [sq_nonneg (e.symm Complex.I)]
  · exact hp.ne_zero (CharP.eq ℚ hc (CharP.ofCharZero ℚ))

/-- The fixed square root `√q` is nonzero (the coefficients have characteristic zero). -/
theorem FiniteGlobalCurveSetting.sqrtQ_ne_zero {F : Type*} [Field F] {k : Type*} [Field k]
    (S : FiniteGlobalCurveSetting F k) : S.sqrtQ ≠ 0 := by
  obtain ⟨n, -, hq⟩ := S.q_spec
  intro h0
  have hq0 : (S.q : k) = 0 := by rw [← S.sqrtQ_sq, h0]; ring
  have hpos : S.q ≠ 0 := by rw [hq]; exact pow_ne_zero _ S.ringChar_ne_zero
  rcases S.coefficients with ⟨-, ⟨e⟩⟩ | ⟨p, ℓ, _, -, -, -, -, ⟨e⟩⟩
  · have h1 := congrArg e hq0
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h1
    exact hpos h1
  · have h1 := congrArg e hq0
    rw [map_natCast, map_zero, ← map_natCast (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])),
      map_eq_zero, Nat.cast_eq_zero] at h1
    exact hpos h1

end GeometricLanglands
