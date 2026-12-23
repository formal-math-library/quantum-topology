/-
The matrix of a crossing of a band at a root of unity.
-/
import Canon.Lemmas.TwistKnots.TwistChain

/-!
# The matrix of a crossing

One more crossing of a twisted band multiplies its vector by a triangular matrix of `q`-binomial
coefficients.  At a root of unity, after a change of the phases, the complex conjugate of this
matrix is its inverse.

## Main definitions

* `KashaevVolumeConjecture.TwoBridge.crossingMatrix`

## Main results

* `KashaevVolumeConjecture.TwoBridge.map_crossingMatrix_mul`: the inverse matrix.
* `KashaevVolumeConjecture.TwoBridge.crossingMatrix_sq_apply`: the matrix of two crossings.
-/

noncomputable section

open Complex Finset Matrix
open scoped Real

namespace KashaevVolumeConjecture.TwoBridge

open TwistKnots

variable {N : ℕ}

/-- The number `exp (π i / N)`. -/
def halfRoot (N : ℕ) : ℂ := exp (π * I / N)

/-- The matrix of a crossing. -/
def crossingMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := fun v w =>
  if v ≤ w then (halfRoot N)⁻¹ ^ ((N - 1 - v) * w : ℕ) *
    (sineProduct N w / (sineProduct N v * sineProduct N (w - v))) else 0

theorem halfRoot_ne_zero (N : ℕ) : halfRoot N ≠ 0 := exp_ne_zero _

theorem halfRoot_sq (N : ℕ) : halfRoot N ^ 2 = unitRoot N := by
  rw [halfRoot, unitRoot, ← exp_nat_mul]
  ring_nf

theorem halfRoot_pow (hN : N ≠ 0) : halfRoot N ^ N = -1 := by
  rw [halfRoot, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN), exp_pi_mul_I]

theorem one_sub_unitRoot_pow (N m : ℕ) : 1 - unitRoot N ^ m =
    -I * halfRoot N ^ m * (2 * Real.sin (π * m / N) : ℝ) := by
  have h1 : halfRoot N ^ m = exp (π * m / N * I) := by
    rw [halfRoot, ← exp_nat_mul]
    ring_nf
  have h2 := exp_ne_zero (π * m / N * I)
  rw [← halfRoot_sq, ← pow_mul, mul_comm 2, pow_mul, h1]
  push_cast
  rw [sin, neg_mul (π * m / N : ℂ), exp_neg]
  generalize exp (π * m / N * I) = e at h2 ⊢
  field_simp
  rw [I_sq]
  ring

/-- The symbol `(q)ₙ` at a root of unity. -/
theorem qSymbol_unitRoot (N n : ℕ) : qSymbol (unitRoot N) n =
    (-I) ^ n * halfRoot N ^ (n + 1).choose 2 * sineProduct N n := by
  induction n with
  | zero => simp [qSymbol, sineProduct]
  | succ n ih =>
    rw [qSymbol_succ, ih, one_sub_unitRoot_pow, sineProduct, sineProduct, prod_range_succ,
      Nat.choose_succ_succ' (n + 1), Nat.choose_one_right]
    push_cast
    ring

theorem sineProduct_pos_of_lt {n : ℕ} (hn : n < N) : 0 < sineProduct N n := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  refine prod_pos fun m hm => mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  have h : (m : ℝ) + 1 < N := by exact_mod_cast (by have := mem_range.1 hm; omega : m + 1 < N)
  rw [div_lt_iff₀ hN]
  exact mul_lt_mul_of_pos_left h Real.pi_pos

/-- The reflection of the products of sines. -/
theorem sineProduct_mul_sineProduct {m n : ℕ} (h : m + n + 1 = N) :
    sineProduct N m * sineProduct N n = N := by
  have hN : N ≠ 0 := by omega
  have h1 : sineProduct N m * sineProduct N n = sineProduct N (m + n) := by
    rw [sineProduct, sineProduct, sineProduct, prod_range_add]
    congr 1
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [show i + d + 1 - 1 - i = d by omega, ← Real.sin_pi_sub]
    congr 2
    rw [← h]
    push_cast
    field_simp
    ring
  have h2 : qSymbol (unitRoot N) (m + n) = N := by
    have h3 := isPrimitiveRoot_unitRoot hN
    subst h
    rw [qSymbol, h3.prod_one_sub_pow_eq_order]
    push_cast
    rfl
  have h3 := congrArg norm h2
  rw [qSymbol_unitRoot, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_I, one_pow, one_mul,
    halfRoot, mul_div_right_comm, ← ofReal_natCast, ← ofReal_div, norm_exp_ofReal_mul_I, one_pow,
    one_mul, norm_real, norm_real, Real.norm_of_nonneg (sineProduct_pos_of_lt (by omega)).le,
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at h3
  rw [h1, h3]

theorem choose_two_add (i d : ℕ) :
    (i + d + 1).choose 2 = (i + 1).choose 2 + (d + 1).choose 2 + i * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (i + d + 1), ih, Nat.choose_succ_succ' (d + 1),
      Nat.choose_one_right, Nat.choose_one_right]
    ring

/-- The entries of the matrix of a crossing. -/
theorem twistEntry_unitRoot {i d : ℕ} (h : i + d < N) : twistEntry (unitRoot N) (i + d) i =
    (-1) ^ i * halfRoot N ^ (i * (i + d + 1)) *
      (sineProduct N (i + d) / (sineProduct N i * sineProduct N d)) := by
  have h0 := halfRoot_ne_zero N
  have h1 := (sineProduct_pos_of_lt (N := N) (n := i) (by omega)).ne'
  have h2 := (sineProduct_pos_of_lt (N := N) (n := d) (by omega)).ne'
  have h3 : (i + 1).choose 2 * 2 = i * (i + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (i + 1), Nat.div_mul_cancel
      (Nat.even_mul_succ_self i).two_dvd]
  rw [twistEntry, Nat.add_sub_cancel_left, qSymbol_unitRoot, qSymbol_unitRoot, qSymbol_unitRoot,
    choose_two_add, ← halfRoot_sq, ← pow_mul, mul_comm 2, h3,
    show i * (i + d + 1) = i * (i + 1) + i * d by ring]
  simp only [pow_add]
  have h4 : (-I) ^ i ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)
  have h5 : (-I) ^ d ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)
  have h6 := ofReal_ne_zero.2 h1
  have h7 := ofReal_ne_zero.2 h2
  field_simp

theorem norm_halfRoot (N : ℕ) : ‖halfRoot N‖ = 1 := by
  rw [halfRoot, mul_div_right_comm, ← ofReal_natCast, ← ofReal_div, norm_exp_ofReal_mul_I]

theorem two_mul_sin_eq (N m : ℕ) : ((2 * Real.sin (π * m / N) : ℝ) : ℂ) =
    -I * (halfRoot N ^ m - (halfRoot N)⁻¹ ^ m) := by
  have h := one_sub_unitRoot_pow N m
  have h0 := pow_ne_zero m (halfRoot_ne_zero N)
  rw [← halfRoot_sq, ← pow_mul, mul_comm 2, pow_mul] at h
  rw [inv_pow]
  generalize halfRoot N ^ m = x at h h0 ⊢
  field_simp
  linear_combination -I * h + x * ((2 * Real.sin (π * m / N) : ℝ) : ℂ) * I_sq

/-- The `q`-binomial theorem. -/
theorem sum_neg_pow_mul {n : ℕ} (hn : n < N) (x : ℂ) :
    ∑ k ∈ range (n + 1), (-x) ^ k * halfRoot N ^ (k * (n + 1)) /
      (sineProduct N k * sineProduct N (n - k)) =
    (∏ t ∈ range n, (1 - x * unitRoot N ^ (t + 1))) / sineProduct N n := by
  have hω := halfRoot_ne_zero N
  set s : ℕ → ℂ := fun m => ((2 * Real.sin (π * m / N) : ℝ) : ℂ) with hs
  have hS : ∀ m, ((sineProduct N (m + 1) : ℝ) : ℂ) = sineProduct N m * s m.succ := fun m => by
    rw [sineProduct, prod_range_succ, ← sineProduct, ofReal_mul, hs]
    push_cast
    rfl
  have hp : ∀ m < N, ((sineProduct N m : ℝ) : ℂ) ≠ 0 := fun m hm =>
    ofReal_ne_zero.2 (sineProduct_pos_of_lt hm).ne'
  have hs0 : s 0 = 0 := by simp [hs]
  induction n with
  | zero => simp [sineProduct]
  | succ n ih =>
    have hsn : s (n + 1) ≠ 0 := right_ne_zero_of_mul (hS n ▸ hp _ hn)
    rw [prod_range_succ, hS, ← div_mul_div_comm, ← ih (by omega), ← mul_div_assoc, eq_div_iff hsn,
      mul_comm _ (s (n + 1)), mul_one_sub, mul_sum, sum_mul, ← sum_sub_distrib]
    set A : ℕ → ℂ := fun k => (-x) ^ k * halfRoot N ^ (k * (n + 2)) *
      ((halfRoot N)⁻¹ ^ k * s (n + 1 - k)) / (sineProduct N k * sineProduct N (n + 1 - k)) with hA
    set B : ℕ → ℂ := fun k => (-x) ^ k * halfRoot N ^ (k * (n + 2)) *
      (halfRoot N ^ (n + 1 - k) * s k) / (sineProduct N k * sineProduct N (n + 1 - k)) with hB
    have h1 : ∀ k ∈ range (n + 1 + 1), s (n + 1) * ((-x) ^ k * halfRoot N ^ (k * (n + 1 + 1)) /
        (sineProduct N k * sineProduct N (n + 1 - k))) = A k + B k := by
      intro k hk
      rw [mem_range] at hk
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k ≤ n + 1 by omega)
      have e3 : s (n + 1) = (halfRoot N)⁻¹ ^ k * s d + halfRoot N ^ d * s k := by
        rw [hd]
        simp only [hs, two_mul_sin_eq, pow_add]
        ring
      simp only [hA, hB, e3, show n + 1 - k = d by omega]
      ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_range_succ A, sum_range_succ' B,
      show A (n + 1) = 0 by simp [hA, hs0], show B 0 = 0 by simp [hB, hs0], add_zero, add_zero,
      ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    have p1 := hp k (by omega)
    have p2 := hp d (by omega)
    have p3 := hp (k + 1) (by omega)
    have p4 := hp (d + 1) (by omega)
    simp only [hA, hB, show k + d + 1 - k = d + 1 by omega, show k + d + 1 - (k + 1) = d by omega,
      Nat.add_sub_cancel_left]
    rw [hS] at p3 p4
    have p5 := right_ne_zero_of_mul p3
    have p6 := right_ne_zero_of_mul p4
    rw [hS, hS, inv_pow, ← halfRoot_sq]
    field_simp
    ring

theorem star_halfRoot (N : ℕ) : (starRingEnd ℂ) (halfRoot N) = (halfRoot N)⁻¹ := by
  rw [halfRoot, ← exp_conj, ← exp_neg]
  simp [neg_div]

/-- A sum over the numbers between two numbers. -/
theorem sum_between {v w : Fin N} {n : ℕ} (h : w.val = v + n) (F : ℕ → ℂ) :
    ∑ m : Fin N, (if v ≤ m ∧ m ≤ w then F (m - v) else 0) = ∑ k ∈ range (n + 1), F k := by
  have hw := w.isLt
  rw [← sum_filter]
  refine sum_nbij (fun m : Fin N => m.val - v.val) ?_ ?_ ?_ fun _ _ => rfl
  · intro m hm
    have h := (mem_filter.1 hm).2
    have h1 := Fin.le_def.1 h.1
    have h2 := Fin.le_def.1 h.2
    rw [mem_range]
    omega
  · intro m hm m' hm' h
    have h1 := Fin.le_def.1 (mem_filter.1 (mem_coe.1 hm)).2.1
    have h2 := Fin.le_def.1 (mem_filter.1 (mem_coe.1 hm')).2.1
    simp only at h
    exact Fin.ext (by omega)
  · intro k hk
    rw [coe_range, Set.mem_Iio] at hk
    exact ⟨⟨v + k, by omega⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, Fin.le_def.2 (by simp),
      Fin.le_def.2 (by simp; omega)⟩), by simp⟩

/-- The complex conjugate of the matrix of a crossing is its inverse. -/
theorem map_crossingMatrix_mul (N : ℕ) :
    (crossingMatrix N).map (starRingEnd ℂ) * crossingMatrix N = 1 := by
  have hω := halfRoot_ne_zero N
  ext v w
  have hw := w.isLt
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hvw : v ≤ w
  swap
  · rw [if_neg fun h => hvw h.le]
    refine sum_eq_zero fun m _ => ?_
    by_cases hm : v ≤ m
    · rw [crossingMatrix, if_neg fun h => hvw (hm.trans h), mul_zero]
    · rw [Matrix.map_apply, crossingMatrix, if_neg hm, map_zero, zero_mul]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hvw)
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hw
  set C : ℂ := sineProduct N w / sineProduct N v *
    (halfRoot N ^ (v.val * n) * (halfRoot N)⁻¹ ^ ((N - 1) * n)) with hC
  have h2 : ∀ m : Fin N, (crossingMatrix N).map (starRingEnd ℂ) v m * crossingMatrix N m w =
      if v ≤ m ∧ m ≤ w then C * ((-(unitRoot N)⁻¹) ^ (m - v : ℕ) *
        halfRoot N ^ ((m - v) * (n + 1) : ℕ) /
          (sineProduct N (m - v) * sineProduct N (n - (m - v)))) else 0 := by
    intro m
    rw [Matrix.map_apply, crossingMatrix, crossingMatrix]
    by_cases hm : v ≤ m
    swap
    · rw [if_neg hm, if_neg fun h : v ≤ m ∧ m ≤ w => hm h.1, map_zero, zero_mul]
    by_cases hm' : m ≤ w
    swap
    · rw [if_neg hm', if_neg fun h : v ≤ m ∧ m ≤ w => hm' h.2, mul_zero]
    rw [if_pos hm, if_pos hm', if_pos ⟨hm, hm'⟩]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hm)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hm')
    have hp : ∀ m < N, ((sineProduct N m : ℝ) : ℂ) ≠ 0 := fun m hm =>
      ofReal_ne_zero.2 (sineProduct_pos_of_lt hm).ne'
    have p1 := hp v (by omega)
    have p2 := hp m (by omega)
    have p3 := hp k (by omega)
    have p4 := hp d (by omega)
    have e1 : m.val - v = k := by omega
    have e2 : w.val - m = d := by omega
    have e3 : n - k = d := by omega
    rw [e1, e2, e3, hC, map_mul, map_pow, map_inv₀, star_halfRoot, inv_inv, ← ofReal_mul,
      ← ofReal_div, conj_ofReal, ofReal_div, ofReal_mul]
    have e4 : halfRoot N ^ ((N - 1 - v) * m : ℕ) * (halfRoot N)⁻¹ ^ ((N - 1 - m) * w : ℕ) =
        halfRoot N ^ (v.val * n) * (halfRoot N)⁻¹ ^ ((N - 1) * n) *
          ((-(unitRoot N)⁻¹) ^ k * halfRoot N ^ (k * (n + 1))) := by
      have e5 : (N - 1 - v) * m + (N - 1) * n + 2 * k =
          v * n + (N * k + k * (n + 1)) + (N - 1 - m) * w := by
        have e6 : N * k = (v + k + d + i + 1) * k := congrArg (· * k) (by omega)
        rw [e6, show N - 1 - v.val = k + d + i by omega, show N - 1 - m.val = d + i by omega,
          show N - 1 = v + k + d + i by omega, show n = k + d by omega, hd, hk]
        ring
      have e6 := congrArg (halfRoot N ^ ·) e5
      simp only [pow_add] at e6
      have p5 := pow_ne_zero ((N - 1 - m) * w : ℕ) hω
      have p6 := pow_ne_zero ((N - 1) * n) hω
      rw [pow_mul (halfRoot N) N, halfRoot_pow (by omega)] at e6
      rw [neg_pow, ← halfRoot_sq, inv_pow, inv_pow, inv_pow, ← pow_mul]
      field_simp
      linear_combination e6
    generalize halfRoot N ^ ((N - 1 - v) * m : ℕ) = x1 at e4 ⊢
    generalize (halfRoot N)⁻¹ ^ ((N - 1 - m) * w : ℕ) = x2 at e4 ⊢
    generalize halfRoot N ^ (v.val * n) = x3 at e4 ⊢
    generalize (halfRoot N)⁻¹ ^ ((N - 1) * n) = x4 at e4 ⊢
    generalize (-(unitRoot N)⁻¹) ^ k = x5 at e4 ⊢
    generalize halfRoot N ^ (k * (n + 1)) = x6 at e4 ⊢
    field_simp
    linear_combination sineProduct N w * e4
  rw [sum_congr rfl fun m _ => h2 m, sum_between hn fun k => C * ((-(unitRoot N)⁻¹) ^ k *
    halfRoot N ^ (k * (n + 1)) / (sineProduct N k * sineProduct N (n - k))), ← mul_sum,
    sum_neg_pow_mul (by omega)]
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · have hp := ofReal_ne_zero.2 (sineProduct_pos_of_lt hw).ne'
    obtain rfl : v = w := Fin.ext (by omega)
    simp only [hC, range_zero, prod_empty, mul_zero, pow_zero, mul_one, if_true, div_self hp]
    simp [sineProduct]
  · rw [prod_eq_zero (mem_range.2 h0), zero_div, mul_zero, if_neg fun h => by
      rw [h] at hn
      omega]
    rw [zero_add, pow_one, inv_mul_cancel₀, sub_self]
    exact exp_ne_zero _

/-- **The matrix of two crossings.** -/
theorem crossingMatrix_sq_apply {v w : Fin N} {n : ℕ} (h : w.val = v + n) :
    (crossingMatrix N ^ 2) v w = (halfRoot N)⁻¹ ^ ((N - 1 - v) * (v + w) : ℕ) *
      ((-I) ^ n * halfRoot N ^ ((n + 1).choose 2 + v * n)) *
        (sineProduct N w ^ 2 / (sineProduct N v ^ 2 * sineProduct N n)) := by
  have hω := halfRoot_ne_zero N
  have hw := w.isLt
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hw
  have hp : ∀ m < N, ((sineProduct N m : ℝ) : ℂ) ≠ 0 := fun m hm =>
    ofReal_ne_zero.2 (sineProduct_pos_of_lt hm).ne'
  set C : ℂ := (halfRoot N)⁻¹ ^ ((N - 1 - v) * (v + w) : ℕ) *
    (sineProduct N w / sineProduct N v) with hC
  have h2 : ∀ m : Fin N, crossingMatrix N v m * crossingMatrix N m w =
      if v ≤ m ∧ m ≤ w then C * ((-unitRoot N ^ v.val) ^ (m - v : ℕ) *
        halfRoot N ^ ((m - v) * (n + 1) : ℕ) /
          (sineProduct N (m - v) * sineProduct N (n - (m - v)))) else 0 := by
    intro m
    rw [crossingMatrix, crossingMatrix]
    by_cases hm : v ≤ m
    swap
    · rw [if_neg hm, if_neg fun h : v ≤ m ∧ m ≤ w => hm h.1, zero_mul]
    by_cases hm' : m ≤ w
    swap
    · rw [if_neg hm', if_neg fun h : v ≤ m ∧ m ≤ w => hm' h.2, mul_zero]
    rw [if_pos hm, if_pos hm', if_pos ⟨hm, hm'⟩]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hm)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hm')
    have p1 := hp v (by omega)
    have p2 := hp m (by omega)
    have p3 := hp k (by omega)
    have p4 := hp d (by omega)
    have e1 : m.val - v = k := by omega
    have e2 : w.val - m = d := by omega
    have e3 : n - k = d := by omega
    rw [e1, e2, e3, hC]
    have e4 : (halfRoot N)⁻¹ ^ ((N - 1 - v) * m : ℕ) * (halfRoot N)⁻¹ ^ ((N - 1 - m) * w : ℕ) =
        (halfRoot N)⁻¹ ^ ((N - 1 - v) * (v + w) : ℕ) *
          ((-unitRoot N ^ v.val) ^ k * halfRoot N ^ (k * (n + 1))) := by
      have e5 : N * k + (N - 1 - v) * (v + w) =
          2 * v * k + k * (n + 1) + ((N - 1 - v) * m + (N - 1 - m) * w) := by
        have e6 : N * k = (v + k + d + i + 1) * k := congrArg (· * k) (by omega)
        rw [e6, show N - 1 - v.val = k + d + i by omega, show N - 1 - m.val = d + i by omega,
          show n = k + d by omega, hd, hk]
        ring
      have e6 := congrArg (halfRoot N ^ ·) e5
      simp only [pow_add] at e6
      have p5 := pow_ne_zero ((N - 1 - m) * w : ℕ) hω
      have p6 := pow_ne_zero ((N - 1 - v) * m : ℕ) hω
      have p7 := pow_ne_zero ((N - 1 - v) * (v + w) : ℕ) hω
      rw [pow_mul (halfRoot N) N, halfRoot_pow (by omega)] at e6
      rw [neg_pow, ← halfRoot_sq, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
      have e7 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
      field_simp
      linear_combination (-1) ^ k * e6 - halfRoot N ^ ((N - 1 - v) * (v + w)) * e7
    generalize (halfRoot N)⁻¹ ^ ((N - 1 - v) * m : ℕ) = x1 at e4 ⊢
    generalize (halfRoot N)⁻¹ ^ ((N - 1 - m) * w : ℕ) = x2 at e4 ⊢
    generalize (halfRoot N)⁻¹ ^ ((N - 1 - v) * (v + w) : ℕ) = x3 at e4 ⊢
    generalize (-unitRoot N ^ v.val) ^ k = x4 at e4 ⊢
    generalize halfRoot N ^ (k * (n + 1)) = x5 at e4 ⊢
    field_simp
    linear_combination sineProduct N w * e4
  have h3 : qSymbol (unitRoot N) w = qSymbol (unitRoot N) v *
      ∏ t ∈ range n, (1 - unitRoot N ^ v.val * unitRoot N ^ (t + 1)) := by
    rw [qSymbol, qSymbol, h, prod_range_add]
    congr 1
    exact prod_congr rfl fun t _ => by rw [← pow_add, add_assoc]
  rw [qSymbol_unitRoot, qSymbol_unitRoot, h, choose_two_add] at h3
  rw [pow_two, Matrix.mul_apply, sum_congr rfl fun m _ => h2 m,
    sum_between h fun k => C * ((-unitRoot N ^ v.val) ^ k *
      halfRoot N ^ (k * (n + 1)) / (sineProduct N k * sineProduct N (n - k))), ← mul_sum,
    sum_neg_pow_mul (by omega), hC]
  have p1 := hp v (by omega)
  have p2 := hp n (by omega)
  have p3 : (-I) ^ v.val ≠ 0 := pow_ne_zero _ (by simp)
  have p4 := pow_ne_zero ((v + 1 : ℕ).choose 2) hω
  have h4 : ∏ t ∈ range n, (1 - unitRoot N ^ v.val * unitRoot N ^ (t + 1)) =
      (-I) ^ n * halfRoot N ^ ((n + 1).choose 2 + v * n) * (sineProduct N w / sineProduct N v) := by
    rw [← mul_div_assoc, eq_div_iff p1]
    refine mul_left_cancel₀ p3 (mul_left_cancel₀ p4 ?_)
    rw [show (-I) ^ (v + n : ℕ) = (-I) ^ v.val * (-I) ^ n from pow_add _ _ _, ← h, add_assoc,
      pow_add (halfRoot N)] at h3
    linear_combination -h3
  rw [h4]
  ring

end KashaevVolumeConjecture.TwoBridge

end
