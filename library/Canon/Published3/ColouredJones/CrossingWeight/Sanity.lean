import Canon.Published3.ColouredJones.CrossingWeight
import Canon.ColoredJones.Braid
import Canon.Lemmas.SharedLemmasB.GaussianBinomials
import Canon.Lemmas.ColoredJones.BraidingInverse
import Canon.Lemmas.ColoredJones.BraidingValues
import Canon.Lemmas.QuantumSl2.HabiroPProduct

/-!
# Tests of the weight of a crossing

* Values for the colour 1, where the weights are those of a six-vertex model, and their skein
  relation.
* Up to the powers of `v` that cancel along the arcs of a diagram, the weights are the entries of
  the braiding operators of the library.
* The weights of a positive and of a negative crossing are inverse to each other.
* A kink, closed by an arc with the weights of its two extremes, has the weight 1.
-/

namespace Published3.ColouredJones

open Finset

section General

variable {R : Type*} [CommRing R]

/-- Values. The weights of a positive crossing for the colour 1, and the weight 0 of a label that
exceeds the colour. -/
theorem crossingWeight_one_positive (v : Rˣ) :
    crossingWeight v 1 true 0 0 0 0 = v ∧ crossingWeight v 1 true 1 1 1 1 = v ∧
      crossingWeight v 1 true 1 0 0 1 = v ^ 2 ∧ crossingWeight v 1 true 0 1 1 0 = v ^ 2 ∧
      crossingWeight v 1 true 1 0 1 0 = v * (1 - (v : R) ^ 2) ∧
      crossingWeight v 1 true 0 1 0 1 = 0 ∧ crossingWeight v 1 true 1 1 2 0 = 0 := by
  simp [crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat]

/-- Values. The weights of a negative crossing for the colour 1. -/
theorem crossingWeight_one_negative (v : Rˣ) :
    crossingWeight v 1 false 0 0 0 0 = (v⁻¹ : Rˣ) ∧ crossingWeight v 1 false 1 1 1 1 = (v⁻¹ : Rˣ) ∧
      crossingWeight v 1 false 1 0 0 1 = (v⁻¹ : Rˣ) ^ 2 ∧
      crossingWeight v 1 false 0 1 1 0 = (v⁻¹ : Rˣ) ^ 2 ∧
      crossingWeight v 1 false 0 1 0 1 = (v⁻¹ : Rˣ) * (1 - ((v⁻¹ : Rˣ) : R) ^ 2) ∧
      crossingWeight v 1 false 1 0 1 0 = 0 := by
  have h : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := Units.inv_mul v
  refine ⟨by simp [crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat],
    by simp [crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat],
    by simp [crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat],
    by simp [crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat], ?_,
    by simp [crossingWeight]⟩
  have h2 : crossingWeight v 1 false 0 1 0 1 = -(((v⁻¹ : Rˣ) : R) ^ 3 * (1 - (v : R) ^ 2)) := by
    simp [crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat]
  rw [h2]
  linear_combination ((v⁻¹ : Rˣ) : R) * (((v⁻¹ : Rˣ) : R) * v + 1) * h

/-- Values. Some weights of a positive crossing for the colour 2. -/
theorem crossingWeight_two_positive (v : Rˣ) :
    crossingWeight v 2 true 1 1 1 1 = v ^ 4 ∧
      crossingWeight v 2 true 2 0 2 0 = v ^ 2 * (1 - (v : R) ^ 2) * (1 - (v : R) ^ 4) ∧
      crossingWeight v 2 true 2 0 1 1 = v ^ 3 * (1 - (v : R) ^ 2) ∧
      crossingWeight v 2 true 1 1 2 0 = v ^ 3 * (1 - (v : R) ^ 2) * (1 + (v : R) ^ 2) ^ 2 := by
  have h : Icc 1 2 = ({1, 2} : Finset ℕ) := rfl
  refine ⟨by simp [crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat], ?_,
    by simp [crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat], ?_⟩ <;>
  · simp [crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat, h]
    ring

/-- Property. For the colour 1 the weights satisfy the skein relation of the Jones polynomial. -/
theorem crossingWeight_one_skein (v : Rˣ) (a b c d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : d ≤ 1) :
    ((v⁻¹ : Rˣ) : R) ^ 2 * crossingWeight v 1 true a b c d -
        (v : R) ^ 2 * crossingWeight v 1 false a b c d =
      if a = c ∧ b = d then ((v⁻¹ : Rˣ) : R) - v else 0 := by
  have h : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := Units.inv_mul v
  generalize hw : ((v⁻¹ : Rˣ) : R) = w at h ⊢
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    simp [crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat, hw]
  · linear_combination (w - v) * h
  · linear_combination (w * (w * v + 1) - v * ((w * v) ^ 2 + w * v + 1)) * h
  · ring
  · ring
  · linear_combination (w - v * (w * v + 1)) * h
  · linear_combination (w - v) * h

end General

open LaurentPolynomial ColoredJones

/-- The product of a `q`-factorial and a Gaussian binomial coefficient in terms of the factors
`{j} = v ^ j - v ^ (-j)`. -/
theorem qPochhammerSelf_mul_qBinomial (m k : ℕ) :
    qPochhammerSelf ((v : LaurentPolynomial ℤ) ^ 2) k * qBinomial (v ^ 2) m k =
      (-1) ^ k * T (2 * k * m - k * (k - 1)) * braceFactorial m k := by
  have h1 : ∀ k : ℕ, qFallingProd (v ^ 2) k k =
      (-1) ^ k * qPochhammerSelf ((v : LaurentPolynomial ℤ) ^ 2) k := by
    intro k
    induction k with
    | zero => simp [qFallingProd, qPochhammerSelf]
    | succ k ih =>
      rw [Nat.cast_succ, QuantumSl2.qFallingProd_succ_succ, ih, qPochhammerSelf, qPochhammerSelf,
        prod_Icc_succ_top (by omega), qNum, ← Nat.cast_succ, zpow_natCast, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, Nat.succ_eq_add_one]
      ring
  have h2 : ∀ k : ℕ, qFallingProd (v ^ 2) m k =
      T (2 * k * m - k * (k - 1)) * braceFactorial m k := by
    intro k
    induction k with
    | zero => simp [qFallingProd, braceFactorial]
    | succ k ih =>
      have h3 : qNum (v ^ 2) ((m : ℤ) - k) = T (2 * (m - k)) * brace (m - k) := by
        rw [qNum, ← zpow_natCast v 2, ← zpow_mul, val_v_zpow, brace, mul_sub (T _), ← T_add,
          ← T_add, add_neg_cancel, T_zero, Nat.cast_two]
        congr 2
        ring
      rw [QuantumSl2.qFallingProd_succ, ih, h3, braceFactorial, braceFactorial, prod_range_succ,
        mul_mul_mul_comm, ← T_add]
      congr 2
      push_cast
      ring
  have h4 := QuantumSl2.qFallingProd_eq_qBinomialNat_mul (v ^ 2) m k
  rw [h1, h2] at h4
  have h5 : ((-1 : LaurentPolynomial ℤ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  change _ * qBinomialNat (v ^ 2) m k = _
  linear_combination -(-1 : LaurentPolynomial ℤ) ^ k * h4 -
    qPochhammerSelf ((v : LaurentPolynomial ℤ) ^ 2) k * qBinomialNat (v ^ 2) m k * h5

/-- Agreement. Up to a power of `v` for the framing and one for each of the four arcs, the weights
of a positive crossing are the entries of the braiding operator of the library. -/
theorem crossingWeight_positive_eq (n a b c d : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hd : d ≤ n) :
    crossingWeight v n true a b c d =
      T (n * (n + 2) + 2 * (c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2)) * bPlus (n + 1) (n + 1) a b c d := by
  by_cases h : b ≤ c ∧ c + d = a + b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
    obtain rfl : a = d + k := by omega
    have h1 : ((n + 1 : ℕ) : ℤ) - 1 + k - (d + k : ℕ) = (n - d : ℕ) := by
      rw [Nat.cast_sub hd]
      push_cast
      ring
    rw [crossingWeight, if_pos ⟨⟨ha, hb, hc, hd⟩, h.2.symm, by simp⟩, if_pos rfl, bPlus, if_pos h,
      fPlus, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, ← Nat.cast_sub hd, mul_assoc _
      (qPochhammerSelf _ _), qPochhammerSelf_mul_qBinomial, h1,
      SharedLemmasB.GaussianBinomials.qBinomial_sq, val_v_zpow, val_v_zpow]
    have h2 : ∀ (s x y : LaurentPolynomial ℤ) (e₁ e₂ e₃ f₁ f₂ : ℤ), e₁ + e₂ + e₃ = f₁ + f₂ →
        T e₁ * (s * T e₂ * x) * (T e₃ * y) = T f₁ * (s * T f₂ * y * x) := by
      intro s x y e₁ e₂ e₃ f₁ f₂ h
      have h3 : (T e₁ * T e₂ * T e₃ : LaurentPolynomial ℤ) = T f₁ * T f₂ := by
        rw [← T_add, ← T_add, ← T_add, h]
      linear_combination s * x * y * h3
    apply h2
    rw [Nat.cast_sub hd]
    push_cast
    ring
  · rw [bPlus, if_neg h, mul_zero, crossingWeight, if_neg]
    rintro ⟨-, h1, h2⟩
    simp only [if_true] at h2
    omega

/-- Agreement. Up to a power of `v` for the framing and one for each of the four arcs, the weights
of a negative crossing are the entries of the inverse braiding operator of the library. -/
theorem crossingWeight_negative_eq (n a b c d : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hd : d ≤ n) :
    crossingWeight v n false a b c d =
      T (-(n * (n + 2)) + 2 * (c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2)) *
        bMinus (n + 1) (n + 1) a b c d := by
  by_cases h : c ≤ b ∧ c + d = a + b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
    obtain rfl : d = a + k := by omega
    have h1 : ((n + 1 : ℕ) : ℤ) - 1 + k - (c + k : ℕ) = (n - c : ℕ) := by
      rw [Nat.cast_sub hc]
      push_cast
      ring
    rw [crossingWeight, if_pos ⟨⟨ha, hb, hc, hd⟩, h.2.symm, by simp⟩, if_neg Bool.false_ne_true,
      bMinus, if_pos h, fMinus, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      ← Nat.cast_sub hc, mul_assoc _ (qPochhammerSelf _ _), qPochhammerSelf_mul_qBinomial, h1,
      SharedLemmasB.GaussianBinomials.qBinomial_sq, val_v_zpow, val_v_zpow]
    have h2 : ∀ (s x y : LaurentPolynomial ℤ) (e₁ e₂ e₃ f₁ f₂ : ℤ), s * s = 1 →
        e₁ + e₂ + e₃ = f₁ + f₂ →
        s * T e₁ * (s * T e₂ * x) * (T e₃ * y) = T f₁ * (T f₂ * y * x) := by
      intro s x y e₁ e₂ e₃ f₁ f₂ hs h
      have h3 : (T e₁ * T e₂ * T e₃ : LaurentPolynomial ℤ) = T f₁ * T f₂ := by
        rw [← T_add, ← T_add, ← T_add, h]
      linear_combination s * s * x * y * h3 + T f₁ * T f₂ * x * y * hs
    apply h2
    · rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    · rw [Nat.cast_sub hc]
      push_cast
      ring
  · rw [bMinus, if_neg h, mul_zero, crossingWeight, if_neg]
    rintro ⟨-, h1, h2⟩
    simp only [Bool.false_eq_true, if_false] at h2
    omega

/-- Property. A positive and a negative crossing, one below the other, cancel: the sum over the
labels of the two arcs between them is 1 if the labels below and above agree, and otherwise 0. -/
theorem sum_crossingWeight_mul_crossingWeight (n a b c d : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (hc : c ≤ n) (hd : d ≤ n) :
    ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1),
        crossingWeight v n true a b x y * crossingWeight v n false x y c d =
      if a = c ∧ b = d then 1 else 0 := by
  have h : ∀ x ∈ range (n + 1), ∀ y ∈ range (n + 1),
      crossingWeight v n true a b x y * crossingWeight v n false x y c d =
        T (2 * (c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2)) *
          (bPlus (n + 1) (n + 1) a b x y * bMinus (n + 1) (n + 1) x y c d) := by
    intro x hx y hy
    have hx := Nat.lt_succ_iff.1 (mem_range.1 hx)
    have hy := Nat.lt_succ_iff.1 (mem_range.1 hy)
    rw [crossingWeight_positive_eq n a b x y ha hb hx hy,
      crossingWeight_negative_eq n x y c d hx hy hc hd, mul_mul_mul_comm, ← T_add]
    congr 2
    ring
  rw [sum_congr rfl fun x hx => sum_congr rfl (h x hx)]
  simp_rw [← mul_sum]
  rw [sum_bPlus_mul_bMinus _ _ _ _ _ _ (Nat.lt_succ_iff.2 ha) (Nat.lt_succ_iff.2 hd)]
  split_ifs with h1
  · rw [h1.1, h1.2, mul_one, show 2 * ((c : ℤ) ^ 2 + d ^ 2 - c ^ 2 - d ^ 2) = 0 by ring, T_zero]
  · rw [mul_zero]

/-- Property. A kink has the weight 1: the right arcs of a crossing of either sign are joined by an
arc with one maximum and one minimum, which together have the weight `q ^ ((2 y - n) / 2)` for the
label `y`. -/
theorem sum_crossingWeight_kink (n : ℕ) (s : Bool) (a c : ℕ) (ha : a ≤ n) (hc : c ≤ n) :
    ∑ y ∈ range (n + 1), crossingWeight v n s a y c y * T (2 * (2 * y - n)) =
      if a = c then 1 else 0 := by
  have he : ∀ y : ℕ, (2 * (2 * y - n) : ℤ) = -(2 * (((n + 1 : ℕ) : ℤ) - 1 - 2 * y)) := by
    intro y
    push_cast
    ring
  have hT : ∀ e : ℤ, e + 0 = 0 → (T e : LaurentPolynomial ℤ) = 1 := by
    intro e h
    rw [← add_zero e, h, T_zero]
  cases s
  · have h : ∀ y ∈ range (n + 1), crossingWeight v n false a y c y * T (2 * (2 * y - n)) =
        T (-(n * (n + 2)) + 2 * (c ^ 2 - a ^ 2)) *
          (bMinus (n + 1) (n + 1) a y c y * T (-(2 * (((n + 1 : ℕ) : ℤ) - 1 - 2 * y)))) := by
      intro y hy
      have hy := Nat.lt_succ_iff.1 (mem_range.1 hy)
      rw [crossingWeight_negative_eq n a y c y ha hy hc hy, he, mul_assoc]
      congr 2
      ring
    rw [sum_congr rfl h, ← mul_sum, sum_bMinus_mul_T _ _ _ (Nat.lt_succ_iff.2 ha)
      (Nat.lt_succ_iff.2 hc)]
    by_cases hac : a = c
    · rw [if_pos hac.symm, if_pos hac, ← T_add, hac]
      apply hT
      push_cast
      ring
    · rw [if_neg hac, if_neg (Ne.symm hac), mul_zero]
  · have h : ∀ y ∈ range (n + 1), crossingWeight v n true a y c y * T (2 * (2 * y - n)) =
        T (n * (n + 2) + 2 * (c ^ 2 - a ^ 2)) *
          (bPlus (n + 1) (n + 1) a y c y * T (-(2 * (((n + 1 : ℕ) : ℤ) - 1 - 2 * y)))) := by
      intro y hy
      have hy := Nat.lt_succ_iff.1 (mem_range.1 hy)
      rw [crossingWeight_positive_eq n a y c y ha hy hc hy, he, mul_assoc]
      congr 2
      ring
    rw [sum_congr rfl h, ← mul_sum, sum_bPlus_mul_T _ _ _ (Nat.lt_succ_iff.2 ha)
      (Nat.lt_succ_iff.2 hc)]
    by_cases hac : a = c
    · rw [if_pos hac.symm, if_pos hac, ← T_add, hac]
      apply hT
      push_cast
      ring
    · rw [if_neg hac, if_neg (Ne.symm hac), mul_zero]

end Published3.ColouredJones
