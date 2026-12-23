/-
Tests for the Eichler integrals of a Brieskorn sphere.
-/
import Canon.Lemmas.Links3.QuantumModular.BrieskornEichler
import Canon.Published3.QuantumModular.BrieskornEichler

/-!
# Tests for the Eichler integrals of a Brieskorn sphere

* the value at `1/N` is the radial limit of the integral, and a Gauss sum over a full period;
* for the Poincaré sphere `Σ(2, 3, 5)` the value at `1` is `-2 exp (πi/60)`;
* for `Σ(2, 3, 7)` the value at `1` is zero for the triple `(1, 1, 1)` and `-2 exp (25πi/84)` for
  `(1, 1, 2)`, whose phase is a Chern–Simons invariant of the sphere.
-/

namespace Published3.BrieskornEichlerSanity

open Complex Filter Finset QuantumModular Topology
open scoped Real

/-- The value at `1/N` is the radial limit of the Eichler integral. -/
theorem tendsto_value (p ℓ : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun t : ℝ => brieskornEichler p ℓ (1 / N + t * I)) (𝓝[>] 0)
      (𝓝 (brieskornEichlerValue p ℓ N)) :=
  tendsto_brieskornEichler ℓ hp hN

/-- The value at `1/N` as a Gauss sum over a full period of the sign. -/
theorem value_eq_gauss_sum (p ℓ : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) {N : ℕ} (hN : 0 < N) :
    brieskornEichlerValue p ℓ N = -(∑ n ∈ range (2 * (p 0 * p 1 * p 2) * N),
      (n : ℂ) * (brieskornSign p ℓ n *
        cexp (π * I * (n ^ 2 / (2 * (p 0 * p 1 * p 2) * N))))) / (2 * (p 0 * p 1 * p 2) * N : ℕ) :=
  brieskornEichlerValue_eq ℓ hp hN

/-- The value at `1` when all squares in the support of the sign agree modulo `4P`. -/
theorem value_at_one {p ℓ : Fin 3 → ℕ} {P c : ℕ} (hP : p 0 * p 1 * p 2 = P) (h0 : 0 < P)
    (h : ∀ n < P + 1, brieskornSign p ℓ (n : ℕ) = 0 ∨ n ^ 2 % (4 * P) = c) :
    brieskornEichlerValue p ℓ 1 =
      (∑ n ∈ range (P + 1), brieskornSign p ℓ n * (P - n) : ℤ) / P *
        cexp (π * I * (c / (2 * P))) := by
  have h0' : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have hP' : (p 0 : ℂ) * p 1 * p 2 = P := by rw [← hP]; push_cast; rfl
  rw [brieskornEichlerValue, hP, hP', mul_one, Nat.cast_one, mul_one, mul_one, Int.cast_sum,
    div_eq_mul_inv, sum_mul, sum_mul]
  refine sum_congr rfl fun n hn => ?_
  rcases h n (mem_range.1 hn) with h | h
  · rw [h]
    simp
  · have e : cexp (π * I * (n ^ 2 / (2 * P))) = cexp (π * I * (c / (2 * P))) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(n ^ 2 / (4 * P) : ℕ), ?_⟩
      rw [Int.cast_natCast]
      have h' : ((n ^ 2 : ℕ) : ℂ) = (4 * P * (n ^ 2 / (4 * P)) + c : ℕ) := by
        rw [← h, Nat.div_add_mod]
      push_cast at h' ⊢
      rw [h']
      field_simp
      ring
    rw [e]
    push_cast
    field_simp

/-- For the Poincaré sphere the value at `1` for the triple `(1, 1, 1)`. -/
theorem value_poincare :
    brieskornEichlerValue ![2, 3, 5] ![1, 1, 1] 1 = -2 * cexp (π * I / 60) := by
  rw [value_at_one (P := 30) (c := 1) rfl (by norm_num) (by decide +kernel),
    show ∑ n ∈ range (30 + 1), brieskornSign ![2, 3, 5] ![1, 1, 1] n * ((30 : ℕ) - n) = -60 by
      decide +kernel]
  norm_num
  congr 1
  ring

/-- For `Σ(2, 3, 7)` the value at `1` vanishes for the triple `(1, 1, 1)`. -/
theorem value_one_one : brieskornEichlerValue ![2, 3, 7] ![1, 1, 1] 1 = 0 := by
  rw [value_at_one (P := 42) (c := 1) rfl (by norm_num) (by decide +kernel),
    show ∑ n ∈ range (42 + 1), brieskornSign ![2, 3, 7] ![1, 1, 1] n * ((42 : ℕ) - n) = 0 by
      decide +kernel]
  simp

/-- For `Σ(2, 3, 7)` the value at `1` for the triple `(1, 1, 2)`. -/
theorem value_one_two :
    brieskornEichlerValue ![2, 3, 7] ![1, 1, 2] 1 = -2 * cexp (25 * π * I / 84) := by
  rw [value_at_one (P := 42) (c := 25) rfl (by norm_num) (by decide +kernel),
    show ∑ n ∈ range (42 + 1), brieskornSign ![2, 3, 7] ![1, 1, 2] n * ((42 : ℕ) - n) = -84 by
      decide +kernel]
  norm_num
  congr 1
  ring

end Published3.BrieskornEichlerSanity
