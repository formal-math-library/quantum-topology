import Canon.Published3.QuantumCluster.FormalSeries
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for formal power series in quasi-commuting variables

Every family of coefficients belongs to exactly one series; the monomials multiply and commute by
the rule of the quantum torus, and `X 0` is the unit; for the form `0` the algebra is that of the
formal power series in commuting variables.

In the algebra of two variables with `X Y = q ^ 2 Y X` the square of `X + Y` has the quantum
binomial coefficient `q + q⁻¹`, and for `q = 2` the variables do not commute.
-/

namespace Published3.QuantumPowerSeries.Sanity

section General

variable {R : Type*} [CommRing R] {σ : Type*} {q : Rˣ} {ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ}

/-- Every family of coefficients, with infinitely many non-zero members or not, is the family of
coefficients of exactly one series. -/
theorem existsUnique_coeff (c : (σ →₀ ℕ) → R) :
    ∃! f : QuantumPowerSeries R q ω, ∀ n, coeff n f = c n :=
  ⟨c, fun _ => rfl, fun _ h => funext h⟩

/-- The monomial `X 0` is the unit. -/
theorem X_zero : (X 0 : QuantumPowerSeries R q ω) = 1 := rfl

/-- The product of two monomials. -/
theorem X_mul_X (a b : σ →₀ ℕ) :
    (X a * X b : QuantumPowerSeries R q ω) = ((q ^ ω a b : Rˣ) : R) • X (a + b) := by
  classical
  ext n
  rw [coeff_mul, map_smul, coeff_X, smul_eq_mul]
  have h (p : (σ →₀ ℕ) × (σ →₀ ℕ)) : coeff p.1 (X a : QuantumPowerSeries R q ω) *
      coeff p.2 (X b : QuantumPowerSeries R q ω) = if p = (a, b) then 1 else 0 := by
    obtain ⟨i, j⟩ := p
    simp only [coeff_X, Prod.mk.injEq]
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_antidiagonal]
  exact if_congr eq_comm rfl rfl

/-- For a skew-symmetric form the monomials commute up to the square of the factor of their product.
-/
theorem X_mul_X_comm (a b : σ →₀ ℕ) (h : ω b a = -ω a b) :
    (X a * X b : QuantumPowerSeries R q ω) = ((q ^ (2 * ω a b) : Rˣ) : R) • (X b * X a) := by
  rw [X_mul_X, X_mul_X, h, smul_smul, ← Units.val_mul, ← zpow_add, add_comm b a]
  congr 3
  ring

/-- For the form `0` the series are the formal power series in commuting variables. -/
theorem exists_algEquiv_mvPowerSeries :
    ∃ φ : QuantumPowerSeries R q (0 : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ) ≃ₐ[R] MvPowerSeries σ R,
      ∀ f n, MvPowerSeries.coeff n (φ f) = coeff n f := by
  classical
  refine ⟨AlgEquiv.ofLinearEquiv (LinearEquiv.refl R ((σ →₀ ℕ) → R)) ?_ ?_, fun f n => rfl⟩
  · refine MvPowerSeries.ext fun n => ?_
    rw [MvPowerSeries.coeff_one]
    exact coeff_X (q := q) (ω := 0) 0 n
  · refine fun f g => MvPowerSeries.ext fun n => ?_
    rw [MvPowerSeries.coeff_mul]
    refine (coeff_mul n f g).trans (Finset.sum_congr rfl fun p _ => ?_)
    simp only [factor, AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_mul]
    rfl

end General

section Plane

/-- The form `a 0 * b 1 - a 1 * b 0` on the exponents of two variables. -/
noncomputable def planeForm : (Fin 2 →₀ ℕ) →+ (Fin 2 →₀ ℕ) →+ ℤ :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (a 0 : ℤ) * b 1 - a 1 * b 0)
    fun b c => by simp; ring) fun a b => by ext c; simp; ring

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The square of the sum of two variables with `X Y = q ^ 2 Y X`. -/
theorem add_sq :
    ((X (.single 0 1) + X (.single 1 1)) ^ 2 : QuantumPowerSeries R q planeForm) =
      X (.single 0 2) + ((q : R) + (q⁻¹ : Rˣ)) • X (.single 0 1 + .single 1 1) + X (.single 1 2) := by
  have h0 : planeForm (.single 0 1) (.single 0 1) = 0 := by simp [planeForm]
  have h1 : planeForm (.single 1 1) (.single 1 1) = 0 := by simp [planeForm]
  have h2 : planeForm (.single 0 1) (.single 1 1) = 1 := by simp [planeForm]
  have h3 : planeForm (.single 1 1) (.single 0 1) = -1 := by simp [planeForm]
  rw [pow_two, mul_add, add_mul, add_mul, X_mul_X, X_mul_X, X_mul_X, X_mul_X, h0, h1, h2, h3,
    ← Finsupp.single_add, ← Finsupp.single_add, add_comm (Finsupp.single 1 1)]
  simp only [zpow_zero, Units.val_one, one_smul, zpow_one, zpow_neg, add_smul]
  abel

/-- For `q = 2` the two variables do not commute. -/
theorem not_commute : ¬ Commute (X (.single 0 1) : QuantumPowerSeries ℚ (Units.mk0 2 two_ne_zero) planeForm)
    (X (.single 1 1)) := by
  intro h
  have h2 : planeForm (.single 0 1) (.single 1 1) = 1 := by simp [planeForm]
  have h3 : planeForm (.single 1 1) (.single 0 1) = -1 := by simp [planeForm]
  have h1 := congrArg (coeff (.single 0 1 + .single 1 1)) h.eq
  rw [X_mul_X, X_mul_X, h2, h3, add_comm (Finsupp.single 1 1), map_smul, map_smul, coeff_X,
    if_pos rfl] at h1
  norm_num at h1

end Plane

end Published3.QuantumPowerSeries.Sanity
