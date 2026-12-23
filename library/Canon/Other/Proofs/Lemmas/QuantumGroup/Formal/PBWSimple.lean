import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra

/-!
# Simplest PBW monomials and the factors of the clasp element

The monomials with one non-zero exponent equal to one, and the factor `u''(m) ℏ ^ ‖m‖` of the
clasp element as the coefficient of the quasi-R-matrix.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {d : I → kˣ}

/-- The inverse factorials of zero and one. -/
@[simp] theorem invFactorial_zero (i : I) : invFactorial d i 0 = 1 := by
  simp [invFactorial, qFactorial]

/-- The inverse factorial of one. -/
@[simp] theorem invFactorial_one (i : I) : invFactorial d i 1 = 1 := by
  simp [invFactorial, qFactorial, qInt, qNat]

/-- `exp 0 = 1` in the quantum group. -/
@[simp] theorem K_zero_eq_one [Fintype I] [DecidableEq I] (a : I → I → ℤ) :
    K a d (0 : I →₀ ℤ) = 1 := by
  rw [K]
  convert map_one (mk a d) using 2
  ext n : 1
  cases n <;> simp [expSeries]

variable [Fintype I] [DecidableEq I] (D : CartanDatum I) (w : List I)

omit [DecidableEq I] in
/-- The empty Cartan monomial. -/
@[simp] theorem cartanMonomial_zero (a : I → I → ℤ) : cartanMonomial a d 0 = 1 := by
  simp [cartanMonomial, Finset.noncommProd_eq_pow_card _ _ _ (1 : FormalQuantumGroup a d)]

/-- The monomial with all exponents zero. -/
theorem pbwMonomial_zero : pbwMonomial D d w 0 0 0 = 1 := by
  simp [pbwMonomial]

/-- The monomial of a Cartan exponent alone. -/
theorem pbwMonomial_cartan (κ : I → ℕ) :
    pbwMonomial D d w 0 κ 0 = cartanMonomial D.a d κ := by
  simp [pbwMonomial]

omit [Algebra ℚ k] in
/-- One factor of the clasp element times `ℏ` to its degree. -/
theorem prod_divX_mul_X_pow (v : (PowerSeries k)ˣ) (hv : constantCoeff (v : PowerSeries k) = 1)
    (m : ℕ) :
    ((v ^ (-((m : ℤ) ^ 2)) : (PowerSeries k)ˣ) : PowerSeries k) *
        (∏ j ∈ Finset.range m,
          divX (1 - ((v ^ (2 * (j + 1)) : (PowerSeries k)ˣ) : PowerSeries k))) *
        X ^ m =
      (-1) ^ m * ((v ^ (-(m.choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
        ∏ j ∈ Finset.range m, ((v : PowerSeries k) ^ (j + 1) -
          ((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ (j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hX : ∀ u : PowerSeries k, constantCoeff u = 0 → divX u * X = u := fun u hu ↦ by
      ext n
      cases n with
      | zero => simp [hu]
      | succ n => simp [divX, coeff_succ_mul_X]
    have h1 : ((v ^ (-(((m + 1 : ℕ) : ℤ) ^ 2)) : (PowerSeries k)ˣ) : PowerSeries k) =
        ((v ^ (-((m : ℤ) ^ 2)) : (PowerSeries k)ˣ) : PowerSeries k) *
          ((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ (2 * m + 1) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, inv_zpow', ← zpow_add]
      congr 2
      push_cast
      ring
    have h2 : ((v ^ (-((m + 1).choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) =
        ((v ^ (-(m.choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
          ((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ m := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, inv_zpow', ← zpow_add]
      congr 2
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      ring
    have hd : divX (1 - ((v ^ (2 * (m + 1)) : (PowerSeries k)ˣ) : PowerSeries k)) * X =
        1 - (v : PowerSeries k) ^ (2 * (m + 1)) := by
      rw [Units.val_pow_eq_pow_val]
      exact hX _ (by simp [hv])
    have hkey : ((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ (2 * m + 1) *
        (1 - (v : PowerSeries k) ^ (2 * (m + 1))) =
        -((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ m * ((v : PowerSeries k) ^ (m + 1) -
          ((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ (m + 1)) := by
      have e : ((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) * v = 1 := v.inv_mul
      have ep : ∀ n : ℕ, ((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ n *
          (v : PowerSeries k) ^ n = 1 := fun n ↦ by rw [← mul_pow, e, one_pow]
      set a := ((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)
      set b := (v : PowerSeries k)
      linear_combination (-b) * ep (2 * m + 1) + b * ep m
    rw [Finset.prod_range_succ, Finset.prod_range_succ, h1, h2, pow_succ X m, pow_succ (-1) m]
    calc _ = (((v ^ (-((m : ℤ) ^ 2)) : (PowerSeries k)ˣ) : PowerSeries k) *
          (∏ j ∈ Finset.range m,
            divX (1 - ((v ^ (2 * (j + 1)) : (PowerSeries k)ˣ) : PowerSeries k))) * X ^ m) *
        (((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ (2 * m + 1) *
          (divX (1 - ((v ^ (2 * (m + 1)) : (PowerSeries k)ˣ) : PowerSeries k)) * X)) := by ring
      _ = _ := by rw [ih, hd, hkey]; ring

omit [Fintype I] [DecidableEq I] in
/-- The parameter `q_i` is `1` modulo `ℏ`. -/
theorem constantCoeff_q_eq_one (i : I) : constantCoeff (q d i : PowerSeries k) = 1 := by
  simp [q, QuantumGroup.formalExp, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]

omit [Fintype I] [DecidableEq I] in
/-- `u''(m) ℏ ^ ‖m‖ = ∏ (-1) ^ m_r v_r ^ (-(m_r choose 2)) {m_r}!`, the coefficient with which
`F^(m) ⊗ E^(m)` enters the quasi-R-matrix. -/
theorem claspFactor_mul_X_pow (m : Fin w.length → ℕ) :
    claspFactor d w m * X ^ ∑ r, m r = ∏ r, (-1) ^ m r *
      ((q d (w.get r) ^ (-((m r).choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
      ∏ j ∈ Finset.range (m r), ((q d (w.get r) : PowerSeries k) ^ (j + 1) -
        (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ (j + 1)) := by
  rw [claspFactor, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ prod_divX_mul_X_pow _ (constantCoeff_q_eq_one _) (m r)

end Canon.FormalQuantumGroup

end
