import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The form of `SU(n)` on integer vectors

Weights of `SU(n)` are integer vectors modulo the diagonal and its roots lie among the vectors of
sum zero. The form is the standard one on the parts of sum zero.

## Main definitions

* `Canon.tracelessForm`, `Canon.vectorOfSum`
-/

namespace Canon

variable {n : ℕ}

/-- The standard form of the parts of sum zero: `∑ aᵢ bᵢ - (∑ aᵢ) (∑ bᵢ) / n`. -/
def tracelessForm (a b : Fin n → ℤ) : ℚ :=
  ((∑ i, a i * b i : ℤ) : ℚ) - ((∑ i, a i : ℤ) : ℚ) * ((∑ i, b i : ℤ) : ℚ) / n

theorem tracelessForm_comm (a b : Fin n → ℤ) : tracelessForm a b = tracelessForm b a := by
  simp only [tracelessForm, mul_comm (a _) (b _)]
  ring

theorem tracelessForm_add_left (a a' b : Fin n → ℤ) :
    tracelessForm (a + a') b = tracelessForm a b + tracelessForm a' b := by
  simp only [tracelessForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast
  ring

theorem tracelessForm_add_right (a b b' : Fin n → ℤ) :
    tracelessForm a (b + b') = tracelessForm a b + tracelessForm a b' := by
  rw [tracelessForm_comm, tracelessForm_add_left, tracelessForm_comm b, tracelessForm_comm b']

theorem tracelessForm_smul_left (c : ℤ) (a b : Fin n → ℤ) :
    tracelessForm (c • a) b = c * tracelessForm a b := by
  simp only [tracelessForm, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  push_cast
  ring

theorem tracelessForm_smul_right (c : ℤ) (a b : Fin n → ℤ) :
    tracelessForm a (c • b) = c * tracelessForm a b := by
  rw [tracelessForm_comm, tracelessForm_smul_left, tracelessForm_comm]

theorem tracelessForm_neg_left (a b : Fin n → ℤ) : tracelessForm (-a) b = -tracelessForm a b := by
  have := tracelessForm_smul_left (-1) a b
  simpa using this

/-- The diagonal is in the kernel. -/
theorem tracelessForm_const (c : ℤ) (b : Fin n → ℤ) : tracelessForm (fun _ => c) b = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tracelessForm]
  · have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only [tracelessForm, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

theorem tracelessForm_comp_perm (π : Equiv.Perm (Fin n)) (a b : Fin n → ℤ) :
    tracelessForm (a ∘ π) (b ∘ π) = tracelessForm a b := by
  simp only [tracelessForm, Function.comp_apply]
  rw [Equiv.sum_comp π (fun i => a i * b i), Equiv.sum_comp π a, Equiv.sum_comp π b]

/-- Against a vector of sum zero the form is the dot product. -/
theorem tracelessForm_of_sum_eq_zero (a : Fin n → ℤ) {b : Fin n → ℤ} (hb : ∑ i, b i = 0) :
    tracelessForm a b = ((∑ i, a i * b i : ℤ) : ℚ) := by
  simp [tracelessForm, hb]

/-- The square of a vector of sum zero is even. -/
theorem exists_tracelessForm_self_eq_two_mul {b : Fin n → ℤ} (hb : ∑ i, b i = 0) :
    ∃ k : ℤ, tracelessForm b b = 2 * k := by
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ ∑ i, b i * b i := by
    have h : (2 : ℤ) ∣ ∑ i, (b i * b i - b i) := Finset.dvd_sum fun i _ => by
      rw [← mul_sub_one]
      exact (Int.even_mul_pred_self _).two_dvd
    simpa [Finset.sum_sub_distrib, hb] using h
  exact ⟨k, by rw [tracelessForm_of_sum_eq_zero b hb, hk]; push_cast; ring⟩

/-- The vector of sum `j` with the given first coordinates. -/
def vectorOfSum {m : ℕ} (j : ℤ) (x : Fin m → ℤ) : Fin (m + 1) → ℤ :=
  Fin.snoc x (j - ∑ i, x i)

theorem sum_vectorOfSum {m : ℕ} (j : ℤ) (x : Fin m → ℤ) :
    ∑ i, vectorOfSum j x i = j := by
  simp [vectorOfSum, Fin.sum_univ_castSucc]

end Canon
