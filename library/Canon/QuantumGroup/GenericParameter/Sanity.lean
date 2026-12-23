import Canon.QuantumGroup.GenericParameter
import Mathlib.Analysis.Complex.Norm
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Tests for generic parameters and parameters that are not roots of unity

The inclusion of `ℤ[q ^ (± 1 / d)]` in `ℚ(q ^ (1 / d))` is generic, also after transport along an
isomorphism, while the specialisation `q ^ (1 / d) = 1` of that field is not, nor is any complex
parameter. In `ℂ` the parameters are the nonzero numbers, and not being a root of unity means
exactly that; `2` is not a root of unity and `-1` is one. Over `ℚ` no parameter qualifies.
-/

namespace QuantumGroupGenericParameterSanity

open QuantumGroup LaurentPolynomial

/-- The specialisation of the variable to a unit `u` of a commutative ring. -/
noncomputable def specialise {k : Type*} [CommRing k] (u : kˣ) : LaurentPolynomial ℤ →+* k :=
  LaurentPolynomial.eval₂ (Int.castRingHom k) u

/-- The specialisation at `u` sends the power `T n` of the variable to `u ^ n`. -/
theorem specialise_T {k : Type*} [CommRing k] (u : kˣ) (n : ℤ) :
    specialise u (T n) = ((u ^ n : kˣ) : k) :=
  LaurentPolynomial.eval₂_T _ _ _

/-- The indeterminate of the field of rational functions as a unit. -/
noncomputable def indeterminate : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The canonical inclusion in the field of rational functions is generic. -/
theorem isGenericParameter_inclusion : IsGenericParameter (specialise indeterminate) :=
  ⟨RingEquiv.refl _, by simp [specialise_T, indeterminate]⟩

/-- Genericity is kept under an isomorphism of the target. -/
theorem isGenericParameter_comp {k k' : Type*} [CommRing k] [CommRing k'] (f : k ≃+* k')
    {φ : LaurentPolynomial ℤ →+* k} (h : IsGenericParameter φ) :
    IsGenericParameter (f.toRingHom.comp φ) := by
  obtain ⟨e, he⟩ := h
  exact ⟨f.symm.trans e, by simpa using he⟩

/-- A generic parameter is not `1`. -/
theorem not_isGenericParameter_one : ¬ IsGenericParameter (specialise (1 : (RatFunc ℚ)ˣ)) := by
  rintro ⟨e, he⟩
  rw [specialise_T, one_zpow, Units.val_one, map_one] at he
  have h := RatFunc.eval_X (K := ℚ) (f := RingHom.id ℚ) (a := (0 : ℚ))
  rw [← he, RatFunc.eval_one] at h
  exact one_ne_zero h

/-- The field of rational functions over `ℚ` has no square root of `-1`. -/
theorem mul_self_ne_neg_one (x : RatFunc ℚ) : x * x ≠ -1 := by
  intro h
  have hd : algebraMap (Polynomial ℚ) (RatFunc ℚ) x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero x.denom_ne_zero
  rw [← x.num_div_denom, div_mul_div_comm, div_eq_iff (mul_ne_zero hd hd)] at h
  have h' : x.num * x.num = -(x.denom * x.denom) := by
    apply RatFunc.algebraMap_injective (K := ℚ)
    rw [map_neg, map_mul, map_mul, h]
    ring
  have h'' := congrArg Polynomial.leadingCoeff h'
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_mul,
    x.monic_denom.leadingCoeff] at h''
  nlinarith [mul_self_nonneg x.num.leadingCoeff]

/-- No complex parameter is generic: the field of rational functions has no square root of
`-1`. -/
theorem not_isGenericParameter_complex (φ : LaurentPolynomial ℤ →+* ℂ) :
    ¬ IsGenericParameter φ := by
  rintro ⟨e, -⟩
  exact mul_self_ne_neg_one (e Complex.I)
    (by rw [← map_mul, Complex.I_mul_I, map_neg, map_one])

/-- A generic parameter is not a root of unity. -/
theorem isNotRootOfUnity_inclusion (d : ℕ+) : IsNotRootOfUnity d (specialise indeterminate) :=
  Or.inl isGenericParameter_inclusion

/-- The complex parameter with `q ^ (1 / d) = u` is not a root of unity exactly when no nonzero
power of `u` is `1`. -/
theorem isNotRootOfUnity_complex_iff (d : ℕ+) (u : ℂˣ) :
    IsNotRootOfUnity d (specialise u) ↔ ∀ l : ℤ, l ≠ 0 → (u : ℂ) ^ l ≠ 1 := by
  have hd : ((d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast d.pos.ne'
  constructor
  · rintro (h | ⟨e, he⟩) l hl hu
    · exact not_isGenericParameter_complex _ h
    · refine he l hl ?_
      rw [specialise_T, Units.val_zpow_eq_zpow_val, map_zpow₀, ← zpow_mul, mul_comm, zpow_mul,
        ← map_zpow₀, hu, map_one, one_zpow]
  · intro h
    refine Or.inr ⟨RingEquiv.refl _, fun l hl hq => h (d * l) (mul_ne_zero hd hl) ?_⟩
    rw [zpow_mul]
    simpa [specialise_T] using hq

/-- The complex parameter `2` is not a root of unity. -/
theorem isNotRootOfUnity_two (d : ℕ+) :
    IsNotRootOfUnity d (specialise (Units.mk0 (2 : ℂ) two_ne_zero)) := by
  refine (isNotRootOfUnity_complex_iff d _).2 fun l hl h => hl ?_
  have h' := congrArg (fun z : ℂ => ‖z‖) h
  simp only [Units.val_mk0, norm_zpow, Complex.norm_ofNat, norm_one] at h'
  exact (zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num)) (h'.trans (zpow_zero _).symm)

/-- The complex parameter `-1` is a root of unity. -/
theorem not_isNotRootOfUnity_neg_one (d : ℕ+) : ¬ IsNotRootOfUnity d (specialise (-1 : ℂˣ)) := by
  intro h
  exact (isNotRootOfUnity_complex_iff d _).1 h 2 two_ne_zero (by simp)

/-- Over the rational numbers no parameter is called not a root of unity. -/
theorem not_isNotRootOfUnity_rat (d : ℕ+) (φ : LaurentPolynomial ℤ →+* ℚ) :
    ¬ IsNotRootOfUnity d φ := by
  rintro (⟨e, -⟩ | ⟨e, -⟩)
  · obtain ⟨x, hx⟩ := e.surjective RatFunc.X
    have h : e x = RatFunc.C x :=
      RingHom.congr_fun (Subsingleton.elim e.toRingHom RatFunc.C) x
    rw [h] at hx
    have h' := congrArg RatFunc.intDegree hx
    rw [RatFunc.intDegree_C, RatFunc.intDegree_X] at h'
    exact absurd h' (by decide)
  · have h : e.symm Complex.I * e.symm Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith [mul_self_nonneg (e.symm Complex.I)]

end QuantumGroupGenericParameterSanity
