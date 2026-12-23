import Canon.Published3.Cluster.QuantumDilogarithm
import Canon.Skein.Cluster.FockGoncharov.Dilogarithm
import Mathlib.Tactic

/-!
# Tests of the quantum dilogarithm

The coefficients of a quantum dilogarithm, its existence and uniqueness over a field, its product
formula and its inverse.  The library's series with coefficients in the power series in `q` is one.
-/

namespace Published3.IsQuantumDilogarithm.Tests

open PowerSeries

variable {R : Type} [CommRing R] {q : R} {Ψ : PowerSeries R}

/-- The relation between consecutive coefficients. -/
theorem one_sub_mul_coeff_succ (h : IsQuantumDilogarithm q Ψ) (n : ℕ) :
    (1 - q ^ (2 * (n + 1))) * coeff (n + 1) Ψ = -q * coeff n Ψ := by
  have e := congrArg (coeff (n + 1)) h.2
  rw [coeff_rescale, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
    ← pow_mul] at e
  linear_combination -e

/-- The coefficient of `x ^ n` is `(-q) ^ n / ((1 - q²) (1 - q⁴) ⋯ (1 - q ^ (2 n)))`. -/
theorem prod_mul_coeff (h : IsQuantumDilogarithm q Ψ) (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 - q ^ (2 * (k + 1)))) * coeff n Ψ = (-q) ^ n := by
  induction n with
  | zero => simpa using h.1
  | succ n ih => rw [Finset.prod_range_succ, mul_assoc, one_sub_mul_coeff_succ h, mul_left_comm,
      ih, pow_succ']

/-- Two quantum dilogarithms agree if no `1 - q ^ (2 n)` is a zero divisor. -/
theorem eq_of_regular (hq : ∀ n : ℕ, IsLeftRegular (1 - q ^ (2 * (n + 1)))) {Φ : PowerSeries R}
    (h : IsQuantumDilogarithm q Ψ) (h' : IsQuantumDilogarithm q Φ) : Ψ = Φ := by
  ext n
  induction n with
  | zero => simpa using h.1.trans h'.1.symm
  | succ n ih =>
    exact hq n (show _ * _ = _ * _ by
      rw [one_sub_mul_coeff_succ h, one_sub_mul_coeff_succ h', ih])

/-- Over a field there is exactly one quantum dilogarithm if `q` is not a root of unity. -/
theorem existsUnique {K : Type} [Field K] (q : K) (hq : ∀ n : ℕ, q ^ (2 * (n + 1)) ≠ 1) :
    ∃! Ψ : PowerSeries K, IsQuantumDilogarithm q Ψ := by
  have hq' : ∀ n : ℕ, 1 - q ^ (2 * (n + 1)) ≠ 0 := fun n => sub_ne_zero.2 (hq n).symm
  refine ⟨mk fun n => (-q) ^ n / ∏ k ∈ Finset.range n, (1 - q ^ (2 * (k + 1))), ⟨by simp, ?_⟩,
    fun Φ h => ?_⟩
  · ext n
    rw [coeff_rescale, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul]
    rcases n with _ | n
    · simp
    · have hp : ∏ k ∈ Finset.range n, (1 - q ^ (2 * (k + 1))) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun k _ => hq' k
      have hn := hq' n
      rw [coeff_succ_X_mul, coeff_mk, coeff_mk, Finset.prod_range_succ, ← pow_mul]
      field_simp
      ring
  · ext n
    rw [coeff_mk, eq_div_iff (Finset.prod_ne_zero_iff.2 fun k _ => hq' k), mul_comm,
      prod_mul_coeff h]

/-- In a domain there is none if `q` is a root of unity. -/
theorem not_isQuantumDilogarithm_of_pow_eq_one [IsDomain R] {n : ℕ} (hn : 0 < n)
    (hq : q ^ n = 1) : ¬ IsQuantumDilogarithm q Ψ := by
  intro h
  have h0 : q ≠ 0 := fun e => by simp [e, hn.ne'] at hq
  have e := prod_mul_coeff h n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.prod_range_succ, mul_comm 2, pow_mul, hq, one_pow, sub_self, mul_zero, zero_mul] at e
  exact pow_ne_zero _ (neg_ne_zero.2 h0) e.symm

theorem rescale_one_add (a b : R) : rescale a (1 + C b * X) = 1 + C (a * b) * X := by
  ext n
  rw [coeff_rescale, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_one, coeff_X]
  rcases n with _ | _ | n <;> simp

/-- The product formula: `Ψ(x)` times `(1 + q x) (1 + q³ x) ⋯ (1 + q ^ (2 N - 1) x)` is
`Ψ(q ^ (2 N) x)`. -/
theorem prod_mul (h : IsQuantumDilogarithm q Ψ) (N : ℕ) :
    (∏ a ∈ Finset.range N, (1 + C (q ^ (2 * a + 1)) * X)) * Ψ = rescale (q ^ (2 * N)) Ψ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : rescale (q ^ (2 * (N + 1))) Ψ = rescale (q ^ (2 * N)) (rescale (q ^ 2) Ψ) := by
      ext n
      simp only [coeff_rescale]
      ring
    rw [Finset.prod_range_succ, mul_right_comm, ih, e, h.2, map_mul, rescale_one_add, mul_comm,
      pow_succ]

/-- The inverse series belongs to the inverse parameter. -/
theorem inv {q r : R} {Φ : PowerSeries R} (hqr : q * r = 1) (h : IsQuantumDilogarithm q Ψ)
    (hΦ : Ψ * Φ = 1) : IsQuantumDilogarithm r Φ := by
  have h0 : constantCoeff Φ = 1 := by simpa [h.1] using congrArg constantCoeff hΦ
  refine ⟨h0, ?_⟩
  -- the relation for `r`, with `q² x` in place of `x`
  have hu : (1 + C q * X) * (Ψ * rescale (q ^ 2) Φ) = 1 := by
    rw [← mul_assoc, ← h.2, ← map_mul, hΦ, map_one]
  have e1 : Φ = (1 + C q * X) * rescale (q ^ 2) Φ := by
    calc Φ = Φ * ((1 + C q * X) * (Ψ * rescale (q ^ 2) Φ)) := by rw [hu, mul_one]
      _ = (Ψ * Φ) * ((1 + C q * X) * rescale (q ^ 2) Φ) := by ring
      _ = _ := by rw [hΦ, one_mul]
  have e2 := congrArg (rescale (r ^ 2)) e1
  have e3 : rescale (r ^ 2) (rescale (q ^ 2) Φ) = Φ := by
    ext n
    rw [coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow, ← mul_pow, mul_comm r, hqr]
    simp
  rwa [map_mul, e3, rescale_one_add, show r ^ 2 * q = r by linear_combination r * hqr] at e2

/-- The library's series `Ψ_q(x)`, with coefficients in the power series in `q`, is the quantum
dilogarithm. -/
theorem isQuantumDilogarithm_quantumDilogarithm (R : Type) [CommRing R] :
    IsQuantumDilogarithm (X : PowerSeries R) (quantumDilogarithm R) := by
  have hc : ∀ n : ℕ, constantCoeff (∏ k ∈ Finset.range n,
      (1 - (X : PowerSeries R) ^ (2 * (k + 1)))) = 1 := fun n => by
    rw [map_prod]
    exact Finset.prod_eq_one fun k _ => by simp
  have hp : ∀ n : ℕ, (∏ k ∈ Finset.range n, (1 - (X : PowerSeries R) ^ (2 * (k + 1)))) *
      coeff n (quantumDilogarithm R) = (-X) ^ n := fun n => by
    rw [coeff_quantumDilogarithm, mul_left_comm,
      mul_invOfUnit _ _ (by rw [hc, Units.val_one]), mul_one]
  have h0 : coeff 0 (quantumDilogarithm R) = 1 := by
    have h := hp 0
    rwa [Finset.prod_range_zero, one_mul, pow_zero] at h
  refine ⟨by rwa [coeff_zero_eq_constantCoeff_apply] at h0, ?_⟩
  ext1 n
  rw [coeff_rescale, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul]
  rcases n with _ | n
  · simp
  · have hu : IsUnit (∏ k ∈ Finset.range n, (1 - (X : PowerSeries R) ^ (2 * (k + 1)))) :=
      isUnit_iff_constantCoeff.2 (by rw [hc]; exact isUnit_one)
    rw [coeff_succ_X_mul]
    refine hu.mul_left_cancel ?_
    have h1 := hp n
    have h2 := hp (n + 1)
    rw [Finset.prod_range_succ] at h2
    linear_combination (-X : PowerSeries R) * h1 - h2

end Published3.IsQuantumDilogarithm.Tests
