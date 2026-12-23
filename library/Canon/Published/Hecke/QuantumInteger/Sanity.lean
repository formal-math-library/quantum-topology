import Canon.Published.Hecke.QuantumInteger
import Canon.QuantumGroup.QNumber
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Canon.Skein.Quantum.Integer
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Quantum integers and generic parameters: values and first properties

The quantum integers are computed for small arguments, compared with the geometric sums, with the
quantum integers at a unit of a ring and with the balanced quantum integers, and their rules for
sums, products and negatives are proved. Generic parameters are determined over `ℂ`; `2` and `1`
are generic in `ℚ`, so is an indeterminate, and roots of unity other than `1`, the elements of
finite fields and `1` in positive characteristic are not.
-/

namespace Published.Hecke.Sanity

variable {K : Type*} [Field K]

/-! ### Quantum integers -/

/-- The quotient `[d]_q = (q ^ d - 1) / (q - 1)` at `q ≠ 1`. -/
theorem quantumInteger_eq_div {q : K} (hq : q ≠ 1) (d : ℤ) :
    quantumInteger q d = (q ^ d - 1) / (q - 1) :=
  if_neg hq

/-- At `q = 1` the quantum integer is the integer. -/
theorem quantumInteger_one_left (d : ℤ) : quantumInteger (1 : K) d = d :=
  if_pos rfl

/-- `(q - 1) [d]_q = q ^ d - 1`, also at `q = 1`. -/
theorem sub_one_mul_quantumInteger (q : K) (d : ℤ) :
    (q - 1) * quantumInteger q d = q ^ d - 1 := by
  by_cases hq : q = 1
  · subst hq; simp
  · rw [quantumInteger_eq_div hq, mul_div_cancel₀ _ (sub_ne_zero.2 hq)]

/-- For a natural number `n` the quantum integer is the sum `1 + q + ⋯ + q ^ (n - 1)`. -/
theorem quantumInteger_natCast (q : K) (n : ℕ) : quantumInteger q n = quantumNat q n := by
  by_cases hq : q = 1
  · subst hq; simp [quantumInteger_one_left, quantumNat]
  · rw [quantumInteger_eq_div hq, quantumNat, geom_sum_eq hq, zpow_natCast]

/-- `[0]_q = 0`, `[1]_q = 1` and `[2]_q = 1 + q`. -/
theorem quantumInteger_small (q : K) :
    quantumInteger q 0 = 0 ∧ quantumInteger q 1 = 1 ∧ quantumInteger q 2 = 1 + q := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [quantumNat] using quantumInteger_natCast q 0
  · simpa [quantumNat] using quantumInteger_natCast q 1
  · simpa [quantumNat, Finset.sum_range_succ] using quantumInteger_natCast q 2

/-- Values at `q = 2`: `[3] = 7`, `[-1] = -1/2` and `[-2] = -3/4`. -/
theorem quantumInteger_two_left :
    quantumInteger (2 : ℚ) 3 = 7 ∧ quantumInteger (2 : ℚ) (-1) = -1 / 2 ∧
      quantumInteger (2 : ℚ) (-2) = -3 / 4 := by
  simp only [quantumInteger_eq_div (show (2 : ℚ) ≠ 1 by norm_num)]
  norm_num

/-- The sum rule `[d + e]_q = [d]_q + q ^ d [e]_q`. -/
theorem quantumInteger_add {q : K} (h0 : q ≠ 0) (d e : ℤ) :
    quantumInteger q (d + e) = quantumInteger q d + q ^ d * quantumInteger q e := by
  by_cases hq : q = 1
  · subst hq; simp [quantumInteger_one_left]
  · have h := sub_ne_zero.2 hq
    rw [quantumInteger_eq_div hq, quantumInteger_eq_div hq, quantumInteger_eq_div hq,
      zpow_add₀ h0]
    field_simp
    ring

/-- The rule for negatives, `[-d]_q = -q ^ (-d) [d]_q`. -/
theorem quantumInteger_neg {q : K} (h0 : q ≠ 0) (d : ℤ) :
    quantumInteger q (-d) = -(q ^ (-d) * quantumInteger q d) := by
  have h := quantumInteger_add h0 (-d) d
  rw [neg_add_cancel, (quantumInteger_small q).1] at h
  linear_combination -h

/-- The product rule `[d e]_q = [d]_q [e]_{q ^ d}`. -/
theorem quantumInteger_mul (q : K) (d e : ℤ) (hd : q ^ d ≠ 1) :
    quantumInteger q (d * e) = quantumInteger q d * quantumInteger (q ^ d) e := by
  have hq : q ≠ 1 := by rintro rfl; simp at hd
  have h := sub_ne_zero.2 hq
  have h' := sub_ne_zero.2 hd
  rw [quantumInteger_eq_div hq, quantumInteger_eq_div hq, quantumInteger_eq_div hd, zpow_mul]
  field_simp

/-- At a nonzero element of a field the quantum integer is the one of Habiro's system in `q`, which
is defined without division at every unit of a ring. -/
theorem quantumInteger_eq_qInt (q : Kˣ) (d : ℤ) : quantumInteger (q : K) d = qInt q d := by
  have hnat : ∀ n : ℕ, quantumInteger (q : K) n = ∑ k ∈ Finset.range n, ((q ^ k : Kˣ) : K) :=
    fun n => by rw [quantumInteger_natCast, quantumNat]; simp
  rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
  · simp [qInt, hnat]
  · rw [quantumInteger_neg q.ne_zero, hnat, qInt]
    have h0 : (-(n : ℤ)).toNat = 0 := by omega
    have h1 : (- -(n : ℤ)).toNat = n := by omega
    rw [h0, h1, Finset.range_zero, Finset.sum_empty, zero_sub, neg_inj, Finset.mul_sum,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    congr 2
    omega

/-- The balanced quantum integer `[d]` of a square root `v` of `q` is `v ^ (1 - d) [d]_q`. -/
theorem quantumInteger_sq (v : Kˣ) (d : ℤ) :
    QuantumGroup.qInt v d = ((v ^ (1 - d) : Kˣ) : K) * quantumInteger ((v : K) ^ 2) d := by
  have hnat : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((v ^ ((n : ℤ) - 1 - 2 * (k : ℤ)) : Kˣ) : K) =
        ((v ^ (1 - (n : ℤ)) : Kˣ) : K) * quantumInteger ((v : K) ^ 2) n := fun n => by
    rw [quantumInteger_natCast, quantumNat, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    congr 2
    push_cast [Nat.cast_sub (show k ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp [QuantumGroup.qInt, (quantumInteger_small _).1]
    · rw [QuantumGroup.qInt, Int.sign_natCast_of_ne_zero hn.ne', Int.natAbs_natCast, hnat]
      simp
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp [QuantumGroup.qInt, (quantumInteger_small _).1]
    · rw [QuantumGroup.qInt, Int.sign_neg, Int.sign_natCast_of_ne_zero hn.ne', Int.natAbs_neg,
        Int.natAbs_natCast, hnat, quantumInteger_neg (pow_ne_zero 2 v.ne_zero), ← mul_neg_one,
        ← Units.val_pow_eq_pow_val, ← Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul]
      have h : (v ^ (1 - -(n : ℤ)) : Kˣ) * v ^ (((2 : ℕ) : ℤ) * -(n : ℤ)) = v ^ (1 - (n : ℤ)) := by
        rw [← zpow_add]; congr 1; push_cast; ring
      rw [← h]
      push_cast
      ring

/-- At `q = 0`, outside the range of the notion, `[0] = 0` and `[d] = 1` for `d ≠ 0`. -/
theorem quantumInteger_zero_left (d : ℤ) :
    quantumInteger (0 : K) d = if d = 0 then 0 else 1 := by
  rw [quantumInteger_eq_div zero_ne_one]
  split_ifs with h
  · simp [h]
  · simp [zero_zpow d h]

/-- Away from `q = 1` the quantum integer `[d]_q` vanishes exactly when `q ^ d = 1`. -/
theorem quantumInteger_eq_zero_iff {q : K} (hq : q ≠ 1) (d : ℤ) :
    quantumInteger q d = 0 ↔ q ^ d = 1 := by
  rw [quantumInteger_eq_div hq, div_eq_zero_iff, sub_eq_zero, or_iff_left (sub_ne_zero.2 hq)]

/-! ### Generic parameters -/

/-- Over a field of characteristic zero, a nonzero element is generic exactly when it is `1` or no
root of unity. -/
theorem isGeneric_iff [CharZero K] (q : K) :
    IsGeneric q ↔ q ≠ 0 ∧ ∀ n : ℕ, 0 < n → q ^ n = 1 → q = 1 := by
  refine and_congr_right fun h0 => ?_
  by_cases hq : q = 1
  · subst hq
    simp [quantumInteger_one_left]
  · simp only [ne_eq, quantumInteger_eq_zero_iff hq, hq, imp_false]
    refine ⟨fun h n hn => ?_, fun h d hd h1 => ?_⟩
    · simpa using h n (by exact_mod_cast hn.ne')
    · rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
      · exact h n (by omega) (by simpa using h1)
      · exact h n (by omega) (by simpa using h1)

/-- The square of a nonzero complex number `s` is generic exactly when it is not a nontrivial root
of unity. -/
theorem isGeneric_sq_iff (s : ℂ) :
    IsGeneric (s ^ 2) ↔ s ≠ 0 ∧ ¬ (s ^ 2 ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ (s ^ 2) ^ n = 1) := by
  rw [isGeneric_iff, pow_ne_zero_iff two_ne_zero]
  refine and_congr_right fun _ => ⟨fun h h' => ?_, fun h n hn h1 => ?_⟩
  · obtain ⟨h1, n, hn, hn'⟩ := h'
    exact h1 (h n hn hn')
  · by_contra h2
    exact h ⟨h2, n, hn, h1⟩

/-- The rational numbers `2` and `1` are generic, `-1` and `0` are not. -/
theorem isGeneric_rat :
    IsGeneric (2 : ℚ) ∧ IsGeneric (1 : ℚ) ∧ ¬ IsGeneric (-1 : ℚ) ∧ ¬ IsGeneric (0 : ℚ) := by
  simp only [isGeneric_iff]
  refine ⟨⟨by norm_num, fun n hn h => ?_⟩, ⟨by norm_num, fun _ _ _ => trivial⟩, fun h => ?_,
    fun h => h.1 rfl⟩
  · exact absurd h (one_lt_pow₀ (by norm_num) hn.ne').ne'
  · exact absurd (h.2 2 two_pos (by norm_num)) (by norm_num)

/-- A primitive `n`-th root of unity with `n ≥ 2` is not generic: `[n]` vanishes. -/
theorem not_isGeneric_of_isPrimitiveRoot {q : K} {n : ℕ} (hn : 2 ≤ n) (hq : IsPrimitiveRoot q n) :
    ¬ IsGeneric q := fun h =>
  h.2 n (by omega) ((quantumInteger_eq_zero_iff (hq.ne_one (by omega)) n).2
    (by simpa using hq.pow_eq_one))

/-- In characteristic `p > 0` the parameter `1` is not generic: `[p]_1 = p = 0`. -/
theorem not_isGeneric_one (p : ℕ) (hp : p ≠ 0) [CharP K p] : ¬ IsGeneric (1 : K) := fun h =>
  h.2 p (by exact_mod_cast hp) (by simp [quantumInteger_one_left])

/-- No element of a finite field is generic. -/
theorem not_isGeneric_of_finite [Finite K] (q : K) : ¬ IsGeneric q := fun h => by
  cases nonempty_fintype K
  by_cases hq : q = 1
  · obtain ⟨p, hp⟩ := CharP.exists K
    subst hq
    exact not_isGeneric_one p (CharP.char_ne_zero_of_finite K p) h
  · have hc : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    refine h.2 (Fintype.card K - 1 : ℕ) (by exact_mod_cast hc.ne')
      ((quantumInteger_eq_zero_iff hq _).2 ?_)
    rw [zpow_natCast, FiniteField.pow_card_sub_one_eq_one q h.1]

/-- The indeterminate of a field of rational functions is generic, whatever the characteristic. -/
theorem isGeneric_ratFunc_X : IsGeneric (RatFunc.X : RatFunc K) := by
  have hpow : ∀ n : ℕ, (RatFunc.X : RatFunc K) ^ n = 1 → n = 0 := fun n h => by
    rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial K) (RatFunc K))] at h
    simpa using congrArg Polynomial.natDegree (RatFunc.algebraMap_injective K h)
  have h1 : (RatFunc.X : RatFunc K) ≠ 1 := fun h => one_ne_zero (hpow 1 (by simpa using h))
  refine ⟨RatFunc.X_ne_zero, fun d hd h => hd ?_⟩
  rw [quantumInteger_eq_zero_iff h1] at h
  rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
  · simpa using hpow n (by simpa using h)
  · simpa using hpow n (by simpa using h)

/-- The inverse of a generic parameter is generic. -/
theorem isGeneric_inv {q : K} (h : IsGeneric q) : IsGeneric q⁻¹ := by
  by_cases hq : q = 1
  · simpa [hq] using h
  · refine ⟨inv_ne_zero h.1, fun d hd h0 => h.2 d hd ?_⟩
    rw [quantumInteger_eq_zero_iff (by simpa using hq)] at h0
    rw [quantumInteger_eq_zero_iff hq]
    simpa using h0

end Published.Hecke.Sanity
