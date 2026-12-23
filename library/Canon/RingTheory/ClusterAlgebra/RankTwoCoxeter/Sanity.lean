import Canon.RingTheory.ClusterAlgebra.RankTwoCoxeter
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace RankTwoCoxeterSanity

open RankTwoWeylGroup

/-! ### The two reflections -/

/-- `s₁` sends the simple root `α₁` to `-α₁`. -/
theorem reflectionOne_mulVec_alphaOne (b : ℤ) :
    (reflectionOne b).mulVec ![1, 0] = ![-1, 0] := by
  funext i
  fin_cases i <;> simp [reflectionOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `s₁` sends the simple root `α₂` to `α₂ + b α₁`, that is `α₂ - a₁₂ α₁` for the Cartan matrix
`[[2, -b], [-c, 2]]`. -/
theorem reflectionOne_mulVec_alphaTwo (b : ℤ) :
    (reflectionOne b).mulVec ![0, 1] = ![b, 1] := by
  funext i
  fin_cases i <;> simp [reflectionOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `s₂` sends the simple root `α₁` to `α₁ + c α₂`, that is `α₁ - a₂₁ α₂`. -/
theorem reflectionTwo_mulVec_alphaOne (c : ℤ) :
    (reflectionTwo c).mulVec ![1, 0] = ![1, c] := by
  funext i
  fin_cases i <;> simp [reflectionTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `s₂` sends the simple root `α₂` to `-α₂`. -/
theorem reflectionTwo_mulVec_alphaTwo (c : ℤ) :
    (reflectionTwo c).mulVec ![0, 1] = ![0, -1] := by
  funext i
  fin_cases i <;> simp [reflectionTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `s₁` is an involution. -/
theorem reflectionOne_mul_self (b : ℤ) : reflectionOne b * reflectionOne b = 1 := by
  simp [reflectionOne, Matrix.one_fin_two]

/-- `s₂` is an involution. -/
theorem reflectionTwo_mul_self (c : ℤ) : reflectionTwo c * reflectionTwo c = 1 := by
  simp [reflectionTwo, Matrix.one_fin_two]

/-- Both reflections have determinant `-1`. -/
theorem det_reflection (b c : ℤ) : (reflectionOne b).det = -1 ∧ (reflectionTwo c).det = -1 := by
  simp [reflectionOne, reflectionTwo, Matrix.det_fin_two]

/-- The product `s₁ s₂`. -/
theorem reflectionOne_mul_reflectionTwo (b c : ℤ) :
    reflectionOne b * reflectionTwo c = !![b * c - 1, -b; c, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectionOne, reflectionTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-! ### The value of the Coxeter number -/

/-- The Coxeter number is the order of `s₁ s₂` whenever that order is finite. -/
theorem coxeterNumber_eq_orderOf {b c : ℤ} {n : ℕ} (hn : 0 < n)
    (h : orderOf (reflectionOne b * reflectionTwo c) = n) : coxeterNumber b c = n := by
  rw [coxeterNumber, h, if_neg hn.ne']

/-- The Coxeter number is infinite exactly when no positive power of `s₁ s₂` is the identity. -/
theorem coxeterNumber_eq_top_iff (b c : ℤ) :
    coxeterNumber b c = ⊤ ↔ ∀ n : ℕ, 0 < n → (reflectionOne b * reflectionTwo c) ^ n ≠ 1 := by
  rw [← orderOf_eq_zero_iff']
  unfold coxeterNumber
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (ENat.natCast_ne_top _), fun h' => absurd h' h⟩

/-- Type `A₁ × A₁`, `b = c = 0`: the Coxeter number is `2`. -/
theorem coxeterNumber_zero_zero : coxeterNumber 0 0 = 2 := by
  refine coxeterNumber_eq_orderOf (by norm_num) ?_
  rw [reflectionOne_mul_reflectionTwo, orderOf_eq_iff (by norm_num)]
  refine ⟨by simp [pow_succ, Matrix.one_fin_two], fun m hm hm0 h => ?_⟩
  interval_cases m
  rw [← Matrix.ext_iff] at h
  simp [Fin.forall_fin_two, Matrix.one_fin_two] at h

/-- Type `A₂`, `b = c = 1`: the Coxeter number is `3`. -/
theorem coxeterNumber_one_one : coxeterNumber 1 1 = 3 := by
  refine coxeterNumber_eq_orderOf (by norm_num) ?_
  rw [reflectionOne_mul_reflectionTwo, orderOf_eq_iff (by norm_num)]
  refine ⟨by simp [pow_succ, Matrix.one_fin_two], fun m hm hm0 h => ?_⟩
  interval_cases m <;>
    · rw [← Matrix.ext_iff] at h
      simp [Fin.forall_fin_two, pow_succ, Matrix.one_fin_two] at h

/-- Type `B₂`, `b = 1` and `c = 2`: the Coxeter number is `4`. -/
theorem coxeterNumber_one_two : coxeterNumber 1 2 = 4 := by
  refine coxeterNumber_eq_orderOf (by norm_num) ?_
  rw [reflectionOne_mul_reflectionTwo, orderOf_eq_iff (by norm_num)]
  refine ⟨by simp [pow_succ, Matrix.one_fin_two], fun m hm hm0 h => ?_⟩
  interval_cases m <;>
    · rw [← Matrix.ext_iff] at h
      simp [Fin.forall_fin_two, pow_succ, Matrix.one_fin_two] at h

/-- Type `B₂` with the roles of the roots exchanged, `b = 2` and `c = 1`: again `4`. -/
theorem coxeterNumber_two_one : coxeterNumber 2 1 = 4 := by
  refine coxeterNumber_eq_orderOf (by norm_num) ?_
  rw [reflectionOne_mul_reflectionTwo, orderOf_eq_iff (by norm_num)]
  refine ⟨by simp [pow_succ, Matrix.one_fin_two], fun m hm hm0 h => ?_⟩
  interval_cases m <;>
    · rw [← Matrix.ext_iff] at h
      simp [Fin.forall_fin_two, pow_succ, Matrix.one_fin_two] at h

/-- Type `G₂`, `b = 1` and `c = 3`: the Coxeter number is `6`. -/
theorem coxeterNumber_one_three : coxeterNumber 1 3 = 6 := by
  refine coxeterNumber_eq_orderOf (by norm_num) ?_
  rw [reflectionOne_mul_reflectionTwo, orderOf_eq_iff (by norm_num)]
  refine ⟨by simp [pow_succ, Matrix.one_fin_two], fun m hm hm0 h => ?_⟩
  interval_cases m <;>
    · rw [← Matrix.ext_iff] at h
      simp [Fin.forall_fin_two, pow_succ, Matrix.one_fin_two] at h

/-- Type `G₂` with the roles of the roots exchanged, `b = 3` and `c = 1`: again `6`. -/
theorem coxeterNumber_three_one : coxeterNumber 3 1 = 6 := by
  refine coxeterNumber_eq_orderOf (by norm_num) ?_
  rw [reflectionOne_mul_reflectionTwo, orderOf_eq_iff (by norm_num)]
  refine ⟨by simp [pow_succ, Matrix.one_fin_two], fun m hm hm0 h => ?_⟩
  interval_cases m <;>
    · rw [← Matrix.ext_iff] at h
      simp [Fin.forall_fin_two, pow_succ, Matrix.one_fin_two] at h

/-- For positive `b`, `c` with `b * c ≥ 4` no positive power of `s₁ s₂` is the identity: the
lower left entry of its `n`-th power is at least `n * c`. -/
theorem pow_ne_one_of_four_le {b c : ℤ} (hc : 0 < c) (h : 4 ≤ b * c) (n : ℕ) (hn : 0 < n) :
    (reflectionOne b * reflectionTwo c) ^ n ≠ 1 := by
  rw [reflectionOne_mul_reflectionTwo]
  have hM2 : (!![b * c - 1, -b; c, -1] : Matrix (Fin 2) (Fin 2) ℤ) * !![b * c - 1, -b; c, -1] =
      (b * c - 2) • !![b * c - 1, -b; c, -1] - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have key : ∀ k : ℕ, 0 ≤ ((!![b * c - 1, -b; c, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ k) 1 0 ∧
      ((!![b * c - 1, -b; c, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ k) 1 0 + c ≤
        ((!![b * c - 1, -b; c, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ (k + 1)) 1 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrec : (!![b * c - 1, -b; c, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ (k + 1 + 1) =
          (b * c - 2) • (!![b * c - 1, -b; c, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ (k + 1) -
            (!![b * c - 1, -b; c, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ k := by
        rw [pow_succ, pow_succ, mul_assoc, hM2, mul_sub, Matrix.mul_smul, mul_one, ← pow_succ]
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      rw [hrec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      nlinarith [ih.1, ih.2, mul_nonneg (by linarith : (0 : ℤ) ≤ b * c - 4)
        (by linarith [ih.1, ih.2] :
          (0 : ℤ) ≤ ((!![b * c - 1, -b; c, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ (k + 1)) 1 0)]
  intro h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h10 := congrFun (congrFun h1 1) 0
  rw [Matrix.one_apply_ne (by decide)] at h10
  linarith [(key m).1, (key m).2]

/-- The infinite case: for positive `b`, `c` with `b * c ≥ 4` the Coxeter number is infinite. -/
theorem coxeterNumber_of_four_le {b c : ℤ} (hc : 0 < c) (h : 4 ≤ b * c) :
    coxeterNumber b c = ⊤ :=
  (coxeterNumber_eq_top_iff b c).2 (pow_ne_one_of_four_le hc h)

/-- The affine type with `b = c = 2`: the Coxeter number is infinite. -/
theorem coxeterNumber_two_two : coxeterNumber 2 2 = ⊤ :=
  coxeterNumber_of_four_le (by norm_num) (by norm_num)

/-- The table of values, for positive `b` and `c`: the Coxeter number is `3`, `4`, `6` for
`b * c = 1`, `2`, `3` and infinite for `b * c ≥ 4`; in particular it depends on `b * c` alone. -/
theorem coxeterNumber_table {b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    (b * c = 1 → coxeterNumber b c = 3) ∧ (b * c = 2 → coxeterNumber b c = 4) ∧
      (b * c = 3 → coxeterNumber b c = 6) ∧ (4 ≤ b * c → coxeterNumber b c = ⊤) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, coxeterNumber_of_four_le hc⟩
  · have hb1 : b ≤ 1 := by nlinarith
    obtain rfl : b = 1 := by omega
    obtain rfl : c = 1 := by omega
    exact coxeterNumber_one_one
  · have hb2 : b ≤ 2 := by nlinarith
    interval_cases b
    · obtain rfl : c = 2 := by omega
      exact coxeterNumber_one_two
    · obtain rfl : c = 1 := by omega
      exact coxeterNumber_two_one
  · have hb3 : b ≤ 3 := by nlinarith
    interval_cases b
    · obtain rfl : c = 3 := by omega
      exact coxeterNumber_one_three
    · omega
    · obtain rfl : c = 1 := by omega
      exact coxeterNumber_three_one

/-- The Coxeter number is finite exactly in the finite case `b * c ≤ 3` (for positive `b`, `c`). -/
theorem coxeterNumber_ne_top_iff {b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    coxeterNumber b c ≠ ⊤ ↔ b * c ≤ 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := coxeterNumber_table hb hc
  constructor
  · intro h
    by_contra hbc
    exact h (h4 (by omega))
  · intro hbc
    have hpos : 0 < b * c := mul_pos hb hc
    have hcases : b * c = 1 ∨ b * c = 2 ∨ b * c = 3 := by omega
    rcases hcases with h | h | h
    · rw [h1 h]; exact ENat.natCast_ne_top 3
    · rw [h2 h]; exact ENat.natCast_ne_top 4
    · rw [h3 h]; exact ENat.natCast_ne_top 6

/-- Outside the range of Cartan matrices the table fails: for `b = 0` and `c = 1` the product
`b * c` is `0` but `s₁ s₂` has infinite order. -/
theorem coxeterNumber_zero_one : coxeterNumber 0 1 = ⊤ := by
  rw [coxeterNumber_eq_top_iff]
  intro n hn
  rw [reflectionOne_mul_reflectionTwo]
  have key : ∀ k : ℕ, (!![(0 : ℤ) * 1 - 1, -0; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ k =
      !![(-1) ^ k, 0; (-1) ^ (k + 1) * (k : ℤ), (-1) ^ k] := by
    intro k
    induction k with
    | zero => simp [Matrix.one_fin_two]
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  intro h1
  rw [key n] at h1
  have h10 := congrFun (congrFun h1 1) 0
  simp at h10
  omega

end RankTwoCoxeterSanity
