import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.TorusBraid
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Published3.ColoredJones.MortonSum

/-!
# Tests for Morton's sum

* The sum in the printed form, with the denominator `A ^ 2 - A ^ (-2)` cleared.
* The main property: for coprime `p ≥ 2` and `q`, the sum is the coloured Jones polynomial of the
  closure of the torus braid on `p` strands with `q` twists.
* The sum is symmetric in `p` and `q`, and the sum for `-q` is the one of the mirror image.
* Values: `[N]` for `q = 1`, where the knot is trivial, `1` for the colour `1`, and the values of
  the two trefoils for the colour `2`, which differ.
-/

namespace Published3.MortonSumSanity

open LaurentPolynomial

/-- The terms of the sum, with the denominator cleared. -/
theorem sub_mul_T_mul_qInt (p q m : ℤ) :
    (T 2 - T (-2)) * (T (p * q * m ^ 2 - 2 * p * m) *
        QuantumGroup.qInt ColoredJones.v (1 - q * m)) =
      T (p * q * m ^ 2 - 2 * (p + q) * m + 2) - T (p * q * m ^ 2 - 2 * (p - q) * m - 2) := by
  rw [mul_left_comm, ← ColoredJones.brace_eq_qInt, ColoredJones.brace, mul_sub, ← T_add, ← T_add]
  congr 2 <;> ring

/-- **The printed form of the sum.** -/
theorem sub_mul_mortonSum (p q : ℤ) (N : ℕ) :
    (T 2 - T (-2)) * mortonSum p q N =
      T (p * q * (1 - (N : ℤ) ^ 2)) * ∑ j ∈ Finset.range N,
        (T (p * q * (2 * (j : ℤ) + 1 - N) ^ 2 - 2 * (p + q) * (2 * (j : ℤ) + 1 - N) + 2) -
          T (p * q * (2 * (j : ℤ) + 1 - N) ^ 2 - 2 * (p - q) * (2 * (j : ℤ) + 1 - N) - 2)) := by
  rw [mortonSum, mul_left_comm, Finset.mul_sum]
  simp only [sub_mul_T_mul_qInt]

/-- The difference `A ^ 2 - A ^ (-2)` can be cancelled. -/
theorem T_two_sub_ne_zero : (T 2 - T (-2) : LaurentPolynomial ℤ) ≠ 0 :=
  sub_ne_zero.2 (T_injective.ne (by norm_num))

/-- The torus knots `T(p, q)` and `T(q, p)` are the same, and so are their sums. -/
theorem mortonSum_comm (p q : ℤ) (N : ℕ) : mortonSum p q N = mortonSum q p N := by
  refine mul_left_cancel₀ T_two_sub_ne_zero ?_
  rw [sub_mul_mortonSum, sub_mul_mortonSum, mul_comm p q]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, add_comm p q]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : ((N - 1 - j : ℕ) : ℤ) = N - 1 - j := by
    have := Finset.mem_range.1 hj
    omega
  rw [h]
  congr 1
  ring

/-- **Rosso–Jones and Morton.**  For `p ≥ 2` and `q` coprime to `p` the sum is the coloured Jones
polynomial of the closure of any word of the torus braid on `p` strands with `q` twists; the
variable of the library's polynomial is `A⁻¹`. -/
theorem mortonSum_eq_invert_unnormalized (N p : ℕ) (hp : 2 ≤ p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) (w : List (Fin (p - 1) × Bool))
    (hw : Braid.BraidGroup.mk p (FreeGroup.mk w) = Braid.torusBraid p q) :
    mortonSum p q N = invert (ColoredJones.unnormalized N p w) := by
  rw [ColoredJones.unnormalized_torusBraid N p hp q hpq w hw, mortonSum_comm, mortonSum, map_mul,
    map_sum, invert_T, ← Finset.sum_range_reflect]
  congr 1
  · congr 1
    ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h : ((N - 1 - j : ℕ) : ℤ) = N - 1 - j := by
      have := Finset.mem_range.1 hj
      omega
    rw [map_mul, invert_T, ColoredJones.invert_qInt, h]
    congr 2 <;> ring

/-- The mirror image: the sum of `T(p, -q)` is that of `T(p, q)` at `A⁻¹`. -/
theorem mortonSum_neg (p q : ℤ) (N : ℕ) : mortonSum p (-q) N = invert (mortonSum p q N) := by
  rw [mortonSum, mortonSum, map_mul, map_sum, invert_T, ← Finset.sum_range_reflect]
  congr 1
  · congr 1
    ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h : ((N - 1 - j : ℕ) : ℤ) = N - 1 - j := by
      have := Finset.mem_range.1 hj
      omega
    rw [map_mul, invert_T, ColoredJones.invert_qInt, h]
    congr 2 <;> ring

/-- For `q = 1` the knot is trivial and the sum is `[N]`. -/
theorem mortonSum_one (p : ℤ) (N : ℕ) :
    mortonSum p 1 N = QuantumGroup.qInt ColoredJones.v N := by
  refine mul_left_cancel₀ T_two_sub_ne_zero ?_
  set F : ℕ → LaurentPolynomial ℤ := fun j =>
    T (p * 1 * (2 * (j : ℤ) + 1 - N) ^ 2 - 2 * (p + 1) * (2 * (j : ℤ) + 1 - N) + 2) with hF
  have h : ∑ j ∈ Finset.range N,
      (T (p * 1 * (2 * (j : ℤ) + 1 - N) ^ 2 - 2 * (p - 1) * (2 * (j : ℤ) + 1 - N) - 2) :
        LaurentPolynomial ℤ) = ∑ j ∈ Finset.range N, F (j + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : ((N - 1 - j : ℕ) : ℤ) = N - 1 - j := by
      have := Finset.mem_range.1 hj
      omega
    rw [hF, h]
    push_cast
    congr 1
    ring
  rw [sub_mul_mortonSum, Finset.sum_sub_distrib, h, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub', ← ColoredJones.brace_eq_qInt, ColoredJones.brace, mul_sub, ← T_add,
    ← T_add]
  congr 2 <;> push_cast <;> ring

/-- For the colour `1`, the trivial representation, the sum is `1`. -/
theorem mortonSum_colour_one (p q : ℤ) : mortonSum p q 1 = 1 := by
  simp [mortonSum]

/-- The right-handed trefoil `T(2, 3)` and the colour `2`: the Jones polynomial `t + t³ - t⁴` at
`t = A ^ (-4)`, times `[2]`. -/
theorem mortonSum_trefoil :
    mortonSum 2 3 2 = (T 2 + T (-2)) * (T (-4) + T (-12) - T (-16)) := by
  refine mul_left_cancel₀ T_two_sub_ne_zero ?_
  rw [sub_mul_mortonSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_add, mul_sub, add_mul, sub_mul,
    ← T_add]
  norm_num
  ring

/-- The left-handed trefoil `T(2, -3)` has another sum. -/
theorem mortonSum_trefoil_ne : mortonSum 2 3 2 ≠ mortonSum 2 (-3) 2 := by
  intro h
  rw [mortonSum_neg, mortonSum_trefoil] at h
  have h2 := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (-2)) h
  simp only [mul_add, mul_sub, add_mul, map_add, map_sub, invert_T, ← T_add] at h2
  simp at h2

end Published3.MortonSumSanity
