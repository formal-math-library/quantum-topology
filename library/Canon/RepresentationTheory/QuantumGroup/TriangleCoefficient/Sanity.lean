/-
Tests for the quantum triangle coefficient.
-/
import Canon.RepresentationTheory.QuantumGroup.TriangleCoefficient
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol.Sanity
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity

/-!
# Tests for `QuantumGroup.triangleCoefficient`

The quantum triangle coefficient `Δ(b₀, b₁, b₂)` at `v = q^{1/2}` is computed at small colours:
at `v = 1`, where the quantum factorials are the factorials, at `v = 2`, for every `v`, and at a
primitive cube root of unity, where the radicand is `-1` and the coefficient is `√-1`. It is the
principal square root of the source's quotient of quantum factorials, with the quantum integers
`(v^m - v^{-m})/(v - v⁻¹)`; it is symmetric in the three colours and in `v ↔ v⁻¹`, and it is a
positive real number at a positive real `v`. It is the listed
`QuantumGroup.spinTriangleCoefficient`.
-/

namespace QuantumGroup.TriangleCoefficientSanity

open Finset

/-! ### Values -/

/-- Classical value: at `v = 1`, where `[n]! = n!`, the square of `Δ(½, ½, 0)` is
`1! 0! 0! / 2! = 1/2`. -/
theorem triangleCoefficient_one_half_half_zero_sq :
    triangleCoefficient 1 (1 / 2) (1 / 2) 0 ^ 2 = 1 / 2 := by
  have e1 : ⌊(1 / 2 : ℚ) + 1 / 2 - 0⌋₊ = 1 := by norm_num
  have e2 : ⌊(1 / 2 : ℚ) + 0 - 1 / 2⌋₊ = 0 := by norm_num
  have e3 : ⌊(1 / 2 : ℚ) + 1 / 2 + 0⌋₊ = 1 := by norm_num
  simp only [triangleCoefficient, cpow_half_sq, e1, e2, e3]
  norm_num [prod_range_succ, sum_range_succ]

/-- Classical value: at `v = 1` the square of `Δ(0, 1, 1)` is `0! 0! 2! / 3! = 1/3`; the factorial
of `b₁ + b₂ - b₀ = 2` is the one that counts. -/
theorem triangleCoefficient_one_zero_one_one_sq :
    triangleCoefficient 1 0 1 1 ^ 2 = 1 / 3 := by
  have e1 : ⌊(0 : ℚ) + 1 - 1⌋₊ = 0 := by norm_num
  have e2 : ⌊(1 : ℚ) + 1 - 0⌋₊ = 2 := by norm_num
  have e3 : ⌊(0 : ℚ) + 1 + 1⌋₊ = 2 := by norm_num
  simp only [triangleCoefficient, cpow_half_sq, e1, e2, e3]
  norm_num [prod_range_succ, sum_range_succ]

/-- Quantum value: at `v = 2`, where `[2] = 2 + 1/2 = 5/2`, the square of `Δ(½, ½, 0)` is
`1/[2] = 2/5`. -/
theorem triangleCoefficient_two_half_half_zero_sq :
    triangleCoefficient (Units.mk0 2 two_ne_zero) (1 / 2) (1 / 2) 0 ^ 2 = 2 / 5 := by
  have e1 : ⌊(1 / 2 : ℚ) + 1 / 2 - 0⌋₊ = 1 := by norm_num
  have e2 : ⌊(1 / 2 : ℚ) + 0 - 1 / 2⌋₊ = 0 := by norm_num
  have e3 : ⌊(1 / 2 : ℚ) + 1 / 2 + 0⌋₊ = 1 := by norm_num
  simp only [triangleCoefficient, cpow_half_sq, e1, e2, e3]
  norm_num [prod_range_succ, sum_range_succ]

/-- Classical value: at `v = 1` the square of `Δ(1, 1, 1)` is `1! 1! 1! / 4! = 1/24`. -/
theorem triangleCoefficient_one_one_one_one_sq :
    triangleCoefficient 1 1 1 1 ^ 2 = 1 / 24 := by
  have e1 : ⌊(1 : ℚ) + 1 - 1⌋₊ = 1 := by norm_num
  have e3 : ⌊(1 : ℚ) + 1 + 1⌋₊ = 3 := by norm_num
  simp only [triangleCoefficient, cpow_half_sq, e1, e3]
  norm_num [prod_range_succ, sum_range_succ]

/-- The triangle coefficient of `(0, 0, 0)` is `1`, for every `v`. -/
theorem triangleCoefficient_zero (v : ℂˣ) : triangleCoefficient v 0 0 0 = 1 := by
  simp [triangleCoefficient]

/-- For every `v`, the square of `Δ(½, ½, 0)` is `1/[2] = 1/(v + v⁻¹)`. -/
theorem triangleCoefficient_half_half_zero_sq (v : ℂˣ) :
    triangleCoefficient v (1 / 2) (1 / 2) 0 ^ 2 = ((v : ℂ) + (v : ℂ)⁻¹)⁻¹ := by
  have e1 : ⌊(1 / 2 : ℚ) + 1 / 2 - 0⌋₊ = 1 := by norm_num
  have e2 : ⌊(1 / 2 : ℚ) + 0 - 1 / 2⌋₊ = 0 := by norm_num
  have e3 : ⌊(1 / 2 : ℚ) + 1 / 2 + 0⌋₊ = 1 := by norm_num
  simp only [triangleCoefficient, cpow_half_sq, e1, e2, e3]
  simp [prod_range_succ, sum_range_succ]

/-- For every `v`, the square of `Δ(1, 1, 0)` is `[2]!/[3]! = 1/[3] = 1/(v² + 1 + v⁻²)`, unless
`[2] = 0`. -/
theorem triangleCoefficient_one_one_zero_sq (v : ℂˣ) (hv : (v : ℂ) + (v : ℂ)⁻¹ ≠ 0) :
    triangleCoefficient v 1 1 0 ^ 2 = ((v : ℂ) ^ 2 + 1 + ((v : ℂ) ^ 2)⁻¹)⁻¹ := by
  have e1 : ⌊(1 : ℚ) + 1 - 0⌋₊ = 2 := by norm_num
  have e2 : ⌊(1 : ℚ) + 0 - 1⌋₊ = 0 := by norm_num
  have e3 : ⌊(1 : ℚ) + 1 + 0⌋₊ = 2 := by norm_num
  simp only [triangleCoefficient, cpow_half_sq, e1, e2, e3]
  simp [prod_range_succ, sum_range_succ]
  rw [← div_div, div_self hv, one_div]

/-! ### The library's quantum factorials and the listed coefficient -/

/-- The sum `v^i + v^{i-2} + ⋯ + v^{-i}` is the quantum integer `[i + 1]` of the library,
`balancedInt v (i + 1)`. -/
theorem sum_zpow_eq_balancedInt (v : ℂˣ) (i : ℕ) :
    ∑ k ∈ range (i + 1), (v : ℂ) ^ ((i : ℤ) - 2 * (k : ℤ)) = balancedInt v ((i : ℤ) + 1) := by
  have hs : ((i : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by positivity)
  have hn : ((i : ℤ) + 1).natAbs = i + 1 := by
    rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
  simp only [balancedInt, hs, hn, Int.cast_one, one_mul, Units.val_zpow_eq_zpow_val]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  push_cast
  ring

/-- The product of the sums is the quantum factorial `balancedFactorial v n` of the
library. -/
theorem prod_sum_zpow_eq_balancedFactorial (v : ℂˣ) (n : ℕ) :
    ∏ i ∈ range n, ∑ k ∈ range (i + 1), (v : ℂ) ^ ((i : ℤ) - 2 * (k : ℤ)) =
      balancedFactorial v n :=
  prod_congr rfl fun i _ => sum_zpow_eq_balancedInt v i

/-- Link: the triangle coefficient is the listed `QuantumGroup.spinTriangleCoefficient`, for all
arguments. -/
theorem triangleCoefficient_eq_spinTriangleCoefficient (v : ℂˣ) (b₀ b₁ b₂ : ℚ) :
    triangleCoefficient v b₀ b₁ b₂ = spinTriangleCoefficient v b₀ b₁ b₂ := by
  simp only [triangleCoefficient, spinTriangleCoefficient, prod_sum_zpow_eq_balancedFactorial]

/-! ### The source's formula, symmetries and further values -/

/-- The source's formula. Let `v ≠ ±1` and let `F` be the quantum factorial of the source:
`F 0 = 1` and `F (n + 1) = F n · [n + 1]` with `[m] = {m}/{1} = (v^m - v^{-m})/(v - v⁻¹)`. For
colours `b₀`, `b₁`, `b₂` such that `x = b₀ + b₁ - b₂`, `y = b₀ + b₂ - b₁`, `w = b₁ + b₂ - b₀` and
`s = b₀ + b₁ + b₂` are natural numbers, as they are for an admissible triple, the triangle
coefficient is the principal square root of `F x · F y · F w / F (s + 1)`. -/
theorem triangleCoefficient_eq_sqrt (v : ℂˣ) (hv : (v : ℂ) ≠ (v : ℂ)⁻¹) (F : ℕ → ℂ)
    (h0 : F 0 = 1)
    (hF : ∀ n : ℕ, F (n + 1) =
      F n * (((v : ℂ) ^ (n + 1) - (v : ℂ)⁻¹ ^ (n + 1)) / ((v : ℂ) - (v : ℂ)⁻¹)))
    {b₀ b₁ b₂ : ℚ} {x y w s : ℕ} (hx : (x : ℚ) = b₀ + b₁ - b₂) (hy : (y : ℚ) = b₀ + b₂ - b₁)
    (hw : (w : ℚ) = b₁ + b₂ - b₀) (hs : (s : ℚ) = b₀ + b₁ + b₂) :
    triangleCoefficient v b₀ b₁ b₂ = (F x * F y * F w / F (s + 1)) ^ (1 / 2 : ℂ) := by
  have hv' : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr hv
  have key : ∀ n : ℕ, F n = balancedFactorial v n := by
    intro n
    induction n with
    | zero => simp [h0, balancedFactorial]
    | succ n ih =>
      have h := sub_inv_mul_balancedInt_eq_zpow_sub v ((n : ℤ) + 1)
      have hsucc : balancedFactorial v (n + 1) =
          balancedFactorial v n * balancedInt v ((n : ℤ) + 1) := by
        unfold balancedFactorial
        rw [prod_range_succ]
      rw [hF, ih, hsucc]
      congr 1
      rw [div_eq_iff hv', mul_comm, h, zpow_neg, ← inv_zpow]
      norm_cast
  rw [triangleCoefficient_eq_spinTriangleCoefficient, spinTriangleCoefficient, key, key, key, key,
    ← hx, ← hy, ← hw, ← hs, Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast,
    Nat.floor_natCast]

/-- The triangle coefficient does not change when the first two colours are exchanged. -/
theorem triangleCoefficient_comm (v : ℂˣ) (b₀ b₁ b₂ : ℚ) :
    triangleCoefficient v b₀ b₁ b₂ = triangleCoefficient v b₁ b₀ b₂ := by
  simp only [triangleCoefficient]
  rw [show b₁ + b₀ - b₂ = b₀ + b₁ - b₂ by ring, show b₁ + b₀ + b₂ = b₀ + b₁ + b₂ by ring]
  congr 2
  ring

/-- The triangle coefficient does not change when the colours are permuted cyclically. -/
theorem triangleCoefficient_rotate (v : ℂˣ) (b₀ b₁ b₂ : ℚ) :
    triangleCoefficient v b₀ b₁ b₂ = triangleCoefficient v b₁ b₂ b₀ := by
  simp only [triangleCoefficient]
  rw [show b₁ + b₀ - b₂ = b₀ + b₁ - b₂ by ring, show b₁ + b₂ + b₀ = b₀ + b₁ + b₂ by ring,
    show b₂ + b₀ - b₁ = b₀ + b₂ - b₁ by ring]
  congr 2
  ring

/-- The triangle coefficient does not change when `v` is replaced by `v⁻¹`, that is `q` by
`q⁻¹`. -/
theorem triangleCoefficient_inv (v : ℂˣ) (b₀ b₁ b₂ : ℚ) :
    triangleCoefficient v⁻¹ b₀ b₁ b₂ = triangleCoefficient v b₀ b₁ b₂ := by
  have key : ∀ i : ℕ, ∑ k ∈ range (i + 1), ((v⁻¹ : ℂˣ) : ℂ) ^ ((i : ℤ) - 2 * (k : ℤ)) =
      ∑ k ∈ range (i + 1), (v : ℂ) ^ ((i : ℤ) - 2 * (k : ℤ)) := by
    intro i
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [triangleCoefficient, key]

/-- The principal square root: at a primitive cube root of unity `v`, where `[2] = -1`, the
triangle coefficient `Δ(½, ½, 0)` is `√-1`. -/
theorem triangleCoefficient_cube_root {v : ℂˣ} (hv : IsPrimitiveRoot v 3) :
    triangleCoefficient v (1 / 2) (1 / 2) 0 = Complex.I := by
  rw [triangleCoefficient_eq_spinTriangleCoefficient]
  exact SixJSymbolSanity.spinTriangleCoefficient_cube_root hv

/-- Outside the admissible triples: `(1, 0, 0)` is not admissible, `b₁ + b₂ - b₀` being `-1`;
this argument is replaced by `0`, and the square of the value is `[1]! [1]! [0]! / [2]! = 1/[2]`. -/
theorem triangleCoefficient_one_zero_zero_sq (v : ℂˣ) :
    triangleCoefficient v 1 0 0 ^ 2 = ((v : ℂ) + (v : ℂ)⁻¹)⁻¹ := by
  have e1 : ⌊(1 : ℚ) + 0 - 0⌋₊ = 1 := by norm_num
  have e2 : ⌊(0 : ℚ) + 0 - 1⌋₊ = 0 := by norm_num
  have e3 : ⌊(1 : ℚ) + 0 + 0⌋₊ = 1 := by norm_num
  simp only [triangleCoefficient, cpow_half_sq, e1, e2, e3]
  simp [prod_range_succ, sum_range_succ]

/-- Positivity: at a positive real number `v = t` the triangle coefficient is a positive real
number. -/
theorem triangleCoefficient_pos {t : ℝ} (ht : 0 < t) (b₀ b₁ b₂ : ℚ) :
    ∃ r : ℝ, 0 < r ∧
      triangleCoefficient (Units.mk0 (t : ℂ) (Complex.ofReal_ne_zero.mpr ht.ne')) b₀ b₁ b₂ =
        (r : ℂ) := by
  have key : ∀ n : ℕ, ∃ a : ℝ, 0 < a ∧ ∏ i ∈ range n, ∑ k ∈ range (i + 1),
      ((Units.mk0 (t : ℂ) (Complex.ofReal_ne_zero.mpr ht.ne') : ℂˣ) : ℂ) ^
        ((i : ℤ) - 2 * (k : ℤ)) = (a : ℂ) := by
    intro n
    refine ⟨∏ i ∈ range n, ∑ k ∈ range (i + 1), t ^ ((i : ℤ) - 2 * (k : ℤ)),
      prod_pos fun i _ => sum_pos (fun k _ => zpow_pos ht _) ⟨0, by simp⟩, ?_⟩
    push_cast
    rfl
  obtain ⟨a₁, h₁, e₁⟩ := key ⌊b₀ + b₁ - b₂⌋₊
  obtain ⟨a₂, h₂, e₂⟩ := key ⌊b₀ + b₂ - b₁⌋₊
  obtain ⟨a₃, h₃, e₃⟩ := key ⌊b₁ + b₂ - b₀⌋₊
  obtain ⟨a₄, h₄, e₄⟩ := key (⌊b₀ + b₁ + b₂⌋₊ + 1)
  refine ⟨(a₁ * a₂ * a₃ / a₄) ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  simp only [triangleCoefficient, e₁, e₂, e₃, e₄]
  rw [Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

/-- Classical value, with its root: at `v = 1` the coefficient `Δ(½, ½, 0)` is the positive real
number `√(1/2)`. -/
theorem triangleCoefficient_one_half_half_zero :
    triangleCoefficient 1 (1 / 2) (1 / 2) 0 = ((Real.sqrt (1 / 2) : ℝ) : ℂ) := by
  have e1 : ⌊(1 / 2 : ℚ) + 1 / 2 - 0⌋₊ = 1 := by norm_num
  have e2 : ⌊(1 / 2 : ℚ) + 0 - 1 / 2⌋₊ = 0 := by norm_num
  have e3 : ⌊(1 / 2 : ℚ) + 1 / 2 + 0⌋₊ = 1 := by norm_num
  simp only [triangleCoefficient, e1, e2, e3]
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
  norm_num [prod_range_succ, sum_range_succ]

end QuantumGroup.TriangleCoefficientSanity
