import Canon.Skein.CharacterVariety.Torus

noncomputable section

namespace Skein

namespace TorusCoverRing

/-- Laurent monomials multiply by adding exponents:
`l^a m^b · l^c m^d = l^(a+c) m^(b+d)`.
Catalogue: qt-def-the-space-c-c-with-coordinates-l-m-as-diagonal-sl2-c-pairs. -/
theorem monomial_mul_monomial (a b c d : ℤ) :
    monomial a b * monomial c d = monomial (a + c) (b + d) := by
  simp only [monomial, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]

/-- The Laurent monomial `l^0 m^0` is the unit `1` of `ℂ[l^{±1}, m^{±1}]`.
Catalogue: qt-def-the-space-c-c-with-coordinates-l-m-as-diagonal-sl2-c-pairs. -/
theorem monomial_zero_zero : monomial 0 0 = 1 := by
  simp only [monomial, AddMonoidAlgebra.one_def]
  rfl

/-- For natural exponents, `l^a m^b` is the `a`-th power of `l = monomial 1 0` times the
`b`-th power of `m = monomial 0 1`.
Catalogue: qt-def-the-space-c-c-with-coordinates-l-m-as-diagonal-sl2-c-pairs. -/
theorem monomial_natCast_eq_pow_mul_pow (a b : ℕ) :
    monomial (a : ℤ) (b : ℤ) = monomial 1 0 ^ a * monomial 0 1 ^ b := by
  have hl (n : ℕ) : monomial 1 0 ^ n = monomial (n : ℤ) 0 := by
    induction n with
    | zero => simp only [pow_zero, Nat.cast_zero, monomial_zero_zero]
    | succ n ih =>
      rw [pow_succ, ih, monomial_mul_monomial, Nat.cast_succ, add_zero]
  have hm (n : ℕ) : monomial 0 1 ^ n = monomial 0 (n : ℤ) := by
    induction n with
    | zero => simp only [pow_zero, Nat.cast_zero, monomial_zero_zero]
    | succ n ih =>
      rw [pow_succ, ih, monomial_mul_monomial, Nat.cast_succ, add_zero]
  rw [hl, hm, monomial_mul_monomial, add_zero, zero_add]

/-- The coordinates `l = monomial 1 0` and `m = monomial 0 1` are units of
`ℂ[l^{±1}, m^{±1}]`.
Catalogue: qt-def-the-space-c-c-with-coordinates-l-m-as-diagonal-sl2-c-pairs. -/
theorem exists_units_monomial :
    ∃ u v : TorusCoverRingˣ, (u : TorusCoverRing) = monomial 1 0 ∧
      (v : TorusCoverRing) = monomial 0 1 := by
  have h (a b : ℤ) : monomial a b * monomial (-a) (-b) = 1 := by
    rw [monomial_mul_monomial, add_neg_cancel, add_neg_cancel, monomial_zero_zero]
  exact ⟨(IsUnit.of_mul_eq_one _ (h 1 0)).unit, (IsUnit.of_mul_eq_one _ (h 0 1)).unit,
    IsUnit.unit_spec _, IsUnit.unit_spec _⟩

/-- For all integers `a`, `b`, `l^a m^b` is the `a`-th power of the unit `l = monomial 1 0`
times the `b`-th power of the unit `m = monomial 0 1`.
Catalogue: qt-def-the-space-c-c-with-coordinates-l-m-as-diagonal-sl2-c-pairs. -/
theorem monomial_eq_zpow_mul_zpow (a b : ℤ) (u v : TorusCoverRingˣ)
    (hu : (u : TorusCoverRing) = monomial 1 0) (hv : (v : TorusCoverRing) = monomial 0 1) :
    monomial a b = ((u ^ a * v ^ b : TorusCoverRingˣ) : TorusCoverRing) := by
  have hu' : ((u⁻¹ : TorusCoverRingˣ) : TorusCoverRing) = monomial (-1) 0 := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_)
    rw [hu, monomial_mul_monomial, add_neg_cancel, add_zero, monomial_zero_zero]
  have hv' : ((v⁻¹ : TorusCoverRingˣ) : TorusCoverRing) = monomial 0 (-1) := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_)
    rw [hv, monomial_mul_monomial, add_neg_cancel, add_zero, monomial_zero_zero]
  have hl (n : ℤ) : ((u ^ n : TorusCoverRingˣ) : TorusCoverRing) = monomial n 0 := by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, monomial_zero_zero]
    | succ n ih => rw [zpow_add_one, Units.val_mul, ih, hu, monomial_mul_monomial, add_zero]
    | pred n ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, hu',
        monomial_mul_monomial, add_zero]
  have hm (n : ℤ) : ((v ^ n : TorusCoverRingˣ) : TorusCoverRing) = monomial 0 n := by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, monomial_zero_zero]
    | succ n ih => rw [zpow_add_one, Units.val_mul, ih, hv, monomial_mul_monomial, add_zero]
    | pred n ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, hv',
        monomial_mul_monomial, add_zero]
  rw [Units.val_mul, hl, hm, monomial_mul_monomial, add_zero, zero_add]

/-- Evaluation at `q = (l, m) ∈ ℂ* × ℂ*` sends the Laurent monomial `l^a m^b` to the number
`l^a m^b`.
Catalogue: qt-def-the-space-c-c-with-coordinates-l-m-as-diagonal-sl2-c-pairs. -/
theorem eval_monomial (q : ℂˣ × ℂˣ) (a b : ℤ) :
    eval q (monomial a b) = (q.1 : ℂ) ^ a * (q.2 : ℂ) ^ b := by
  simp only [eval, monomial, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, one_smul, Units.val_mul, Units.val_zpow_eq_zpow_val]

/-- `monomial 1 0` is the coordinate function `l`: its value at `(l, m)` is `l`.
Catalogue: qt-def-the-space-c-c-with-coordinates-l-m-as-diagonal-sl2-c-pairs. -/
theorem eval_monomial_one_zero (q : ℂˣ × ℂˣ) : eval q (monomial 1 0) = q.1 := by
  rw [eval_monomial, zpow_one, zpow_zero, mul_one]

/-- `monomial 0 1` is the coordinate function `m`: its value at `(l, m)` is `m`.
Catalogue: qt-def-the-space-c-c-with-coordinates-l-m-as-diagonal-sl2-c-pairs. -/
theorem eval_monomial_zero_one (q : ℂˣ × ℂˣ) : eval q (monomial 0 1) = q.2 := by
  rw [eval_monomial, zpow_zero, zpow_one, one_mul]

end TorusCoverRing

end Skein
