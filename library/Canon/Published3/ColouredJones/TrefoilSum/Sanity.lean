/-
Tests for the closed formula for the coloured Jones polynomials of the left-handed trefoil.
-/
import Canon.Published3.ColouredJones.TrefoilSum
import Canon.Published3.JonesFunction.Trefoil
import Canon.LinkPoly.ColoredJonesRatio.Sanity
import Canon.LinkPoly.Jones.Sanity

/-!
# Tests for `Published3.leftTrefoilSum`

* The terms that the finite sum leaves out are zero.
* The values for the colours `1`, `2` and `3`: they are the Jones polynomial and the coloured Jones
  polynomials of the diagram of the left-handed trefoil with three crossings.  At `q = -1` the
  colour `2` gives the determinant.
* The form in which Habiro's formula is usually printed, with the sign `(-1) ^ k`.
* The recurrence in the colour, and from it the agreement with Le's formula, that is, with the
  coloured Jones function of the right-handed trefoil at the inverse of the variable.
-/

namespace Published3

open LaurentPolynomial

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The terms with `m ≥ n` of the sum are zero: for `n ≥ 1` the second factor contains
`1 - q ^ (1 - n) q ^ (n - 1)`. -/
theorem qPochhammer_eq_zero {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    Ring.qPochhammer ((q ^ (1 - n : ℤ) : Rˣ) : R) q m = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_range.2 (show n - 1 < m by omega)) ?_
  have : q ^ (1 - n : ℤ) * q ^ (n - 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add, Nat.cast_sub hn]
    simp
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, this, Units.val_one, sub_self]

/-- The colour `1`: the value is `1`. -/
theorem leftTrefoilSum_one : leftTrefoilSum q 1 = 1 := by
  simp [leftTrefoilSum, Ring.qPochhammer]

/-- The colour `2`: the Jones polynomial of the left-handed trefoil, for `q = t⁻¹`. -/
theorem leftTrefoilSum_two : leftTrefoilSum q 2 = (q : R) + (q : R) ^ 3 - (q : R) ^ 4 := by
  have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  have h1 : q ^ (1 - (2 : ℕ) : ℤ) = q⁻¹ := by
    rw [← zpow_neg_one]
    norm_num
  simp only [leftTrefoilSum, Ring.qPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.sum_range_zero, Finset.prod_range_zero, h1, Units.val_pow_eq_pow_val]
  linear_combination ((q : R) ^ 3 - 1) * h

/-- At `q = -1` the colour `2` gives, up to sign, the determinant `3` of the trefoil. -/
theorem leftTrefoilSum_neg_one_two : leftTrefoilSum (-1 : ℤˣ) 2 = -3 := by
  decide

/-- At a fourth root of unity, here `2` modulo `5`, the colour `2` gives `-1`: the trefoil has Arf
invariant `1`. -/
theorem leftTrefoilSum_two_modulo_five : leftTrefoilSum (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ) 2 = -1 := by
  decide

/-- The colour `3`. -/
theorem leftTrefoilSum_three :
    leftTrefoilSum q 3 = (q : R) ^ 2 + (q : R) ^ 5 - (q : R) ^ 7 + (q : R) ^ 8 - (q : R) ^ 9 -
      (q : R) ^ 10 + (q : R) ^ 11 := by
  have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  have h1 : q ^ (1 - (3 : ℕ) : ℤ) = q⁻¹ ^ 2 := by
    rw [← zpow_natCast, inv_zpow', Nat.cast_ofNat, Nat.cast_ofNat]
    norm_num
  simp only [leftTrefoilSum, Ring.qPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.sum_range_zero, Finset.prod_range_zero, h1, Units.val_pow_eq_pow_val]
  generalize ((q⁻¹ : Rˣ) : R) = u at h
  generalize (q : R) = a at h
  have h2 : a * (1 - u ^ 2) = a - u := by linear_combination (-u) * h
  have h3 : a ^ 2 * ((1 - u ^ 2) * (1 - u ^ 2 * a)) = a ^ 2 - a - 1 + u := by
    linear_combination (-1 - a - a * u + u + a * u ^ 2 + a ^ 2 * u ^ 3 - a ^ 2 * u) * h
  linear_combination (1 - a ^ 4) * h2 + (1 - a ^ 4) * (1 - a ^ 5) * h3 + (a ^ 8 - a ^ 4) * h

/-- **The coloured Jones polynomials of the trefoil diagram**: for the colours `2` and `3` the sum
at `q = A ^ 4` is the coloured Jones polynomial of the left-handed trefoil, divided by its value on
the unknot, in the variable `A` of the Kauffman bracket. -/
theorem leftTrefoilSum_eq_coloredJonesRatio {q : (RatFunc ℚ)ˣ}
    (hq : (q : RatFunc ℚ) = RatFunc.X ^ 4) :
    leftTrefoilSum q 2 = LinkPoly.coloredJonesRatio Diagram.Example.trefoilLeft
        Diagram.Example.trefoilLeftOrientation 2 ∧
      leftTrefoilSum q 3 = LinkPoly.coloredJonesRatio Diagram.Example.trefoilLeft
        Diagram.Example.trefoilLeftOrientation 3 := by
  rw [leftTrefoilSum_two, leftTrefoilSum_three, hq,
    LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_trefoilLeft,
    LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_trefoilLeft_three]
  constructor <;> norm_cast <;> ring

/-- **The formula as it is usually printed**: the sum of
`(-1) ^ k q ^ (k (k + 3) / 2) q ^ (n k) (q ^ (-n - 1); q⁻¹)_k (q ^ (1 - n); q)_k`. -/
theorem leftTrefoilSum_eq_signed (n : ℕ) :
    leftTrefoilSum q n = ∑ k ∈ Finset.range n, (-1) ^ k * (q : R) ^ (k * (k + 3) / 2) *
      (q : R) ^ (n * k) * Ring.qPochhammer (((q⁻¹) ^ (n + 1) : Rˣ) : R) ((q⁻¹ : Rˣ) : R) k *
        Ring.qPochhammer ((q ^ (1 - n : ℤ) : Rˣ) : R) q k := by
  have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  refine Finset.sum_congr rfl fun k hk => ?_
  clear hk
  congr 1
  induction k with
  | zero => simp [Ring.qPochhammer]
  | succ k ih =>
    have he : (k + 1) * (k + 1 + 3) / 2 = k * (k + 3) / 2 + (k + 2) := by
      rw [show (k + 1) * (k + 1 + 3) = k * (k + 3) + (k + 2) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]
    have hinv : (q : R) ^ (n + 1 + k) * ((q⁻¹ : Rˣ) : R) ^ (n + 1 + k) = 1 := by
      rw [← mul_pow, h, one_pow]
    unfold Ring.qPochhammer at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ, he]
    simp only [Units.val_pow_eq_pow_val] at ih ⊢
    generalize k * (k + 3) / 2 = e at ih ⊢
    generalize ∏ j ∈ Finset.range k, (1 - ((q⁻¹ : Rˣ) : R) ^ (n + 1) * ((q⁻¹ : Rˣ) : R) ^ j) = P
      at ih ⊢
    linear_combination ((q : R) * (1 - (q : R) ^ (n + 1 + k))) * ih -
      ((-1) ^ k * (q : R) ^ e * (q : R) ^ (n * k) * P * q) * hinv

/-! ### The recurrence in the colour -/

/-- Both sides are the product with one more factor. -/
theorem one_sub_mul_qPochhammer (x q : R) (m : ℕ) :
    (1 - x) * Ring.qPochhammer (x * q) q m = Ring.qPochhammer x q m * (1 - x * q ^ m) := by
  unfold Ring.qPochhammer
  rw [← Finset.prod_range_succ, Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
  exact congrArg (· * (1 - x)) (Finset.prod_congr rfl fun j _ => by rw [pow_succ', mul_assoc])

/-- **The recurrence** in the colour `n` of the coloured Jones polynomials of the trefoil, here from
`n + 1` to `n + 2`. -/
theorem one_sub_mul_leftTrefoilSum (q : Rˣ) (n : ℕ) :
    (1 - (q : R) ^ (n + 2)) * leftTrefoilSum q (n + 2) =
      (q : R) ^ (n + 1) * (1 - (q : R) ^ (2 * n + 3)) -
        (q : R) ^ (3 * n + 5) * (1 - (q : R) ^ (n + 1)) * leftTrefoilSum q (n + 1) := by
  -- `b = q ^ (-1 - n)` is the inverse of `q ^ (n + 1)`
  obtain ⟨b, hb⟩ : ∃ b : R, b = ((q ^ (1 - (n + 2 : ℕ) : ℤ) : Rˣ) : R) := ⟨_, rfl⟩
  have hpb : (q : R) ^ (n + 1) * b = 1 := by
    rw [hb, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      show ((n + 1 : ℕ) : ℤ) + (1 - (n + 2 : ℕ)) = 0 by push_cast; ring, zpow_zero, Units.val_one]
  have hb' : ((q ^ (1 - (n + 1 : ℕ) : ℤ) : Rˣ) : R) = b * q := by
    rw [hb, ← Units.val_mul, ← zpow_add_one]
    congr 2
  -- the sum for `n + 1` may run over one more term
  have h1 : leftTrefoilSum q (n + 1) = ∑ m ∈ Finset.range (n + 2), (q : R) ^ m *
      Ring.qPochhammer ((q : R) ^ (n + 2)) q m * Ring.qPochhammer (b * q) q m := by
    rw [Finset.sum_range_succ, leftTrefoilSum, hb', Units.val_pow_eq_pow_val]
    have h0 : Ring.qPochhammer (b * q) (q : R) (n + 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self n)) ?_
      linear_combination -hpb
    rw [h0, mul_zero, add_zero]
  have h2 : leftTrefoilSum q (n + 2) = ∑ m ∈ Finset.range (n + 2), (q : R) ^ m *
      Ring.qPochhammer ((q : R) ^ (n + 2) * q) q m * Ring.qPochhammer b q m := by
    rw [leftTrefoilSum, hb, Units.val_pow_eq_pow_val, pow_succ _ (n + 2)]
  have h3 : Ring.qPochhammer b (q : R) (n + 2) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self (n + 1))) ?_
    linear_combination -hpb
  -- the certificate
  have key := Finset.sum_range_sub (fun m => ((q : R) ^ (3 * n + 4) - (q : R) ^ (n + 1)) *
    (Ring.qPochhammer ((q : R) ^ (n + 2)) q m * Ring.qPochhammer b q m)) (n + 2)
  rw [h3, mul_zero, mul_zero, zero_sub] at key
  have h4 : (1 - (q : R) ^ (n + 2)) * leftTrefoilSum q (n + 2) +
      (q : R) ^ (3 * n + 5) * (1 - (q : R) ^ (n + 1)) * leftTrefoilSum q (n + 1) =
      ∑ m ∈ Finset.range (n + 2), (((q : R) ^ (3 * n + 4) - (q : R) ^ (n + 1)) *
        (Ring.qPochhammer ((q : R) ^ (n + 2)) q (m + 1) * Ring.qPochhammer b q (m + 1)) -
        ((q : R) ^ (3 * n + 4) - (q : R) ^ (n + 1)) *
          (Ring.qPochhammer ((q : R) ^ (n + 2)) q m * Ring.qPochhammer b q m)) := by
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e1 := one_sub_mul_qPochhammer ((q : R) ^ (n + 2)) q m
    have e2 := one_sub_mul_qPochhammer b (q : R) m
    have e3 : ∀ x : R, Ring.qPochhammer x q (m + 1) = Ring.qPochhammer x q m * (1 - x * q ^ m) :=
      fun x => Finset.prod_range_succ _ m
    rw [e3, e3]
    generalize Ring.qPochhammer ((q : R) ^ (n + 2) * q) q m = A' at *
    generalize Ring.qPochhammer ((q : R) ^ (n + 2)) q m = A at *
    generalize Ring.qPochhammer (b * q) (q : R) m = B' at *
    generalize Ring.qPochhammer b (q : R) m = B at *
    generalize (q : R) ^ m = y at *
    generalize (q : R) = a at *
    linear_combination (y * B) * e1 - (a ^ (n + 1)) ^ 4 * a ^ 2 * y * A * e2 +
      (-(a ^ (n + 1)) ^ 3 * a ^ 2 * y * A * B' +
        A * B * (-y + a ^ (n + 1) * a * y ^ 2 + (a ^ (n + 1)) ^ 2 * a * y)) * hpb
  rw [key] at h4
  have h5 : ∀ x : R, Ring.qPochhammer x q 0 = 1 := fun x => Finset.prod_range_zero _
  rw [h5, h5] at h4
  linear_combination h4

/-- The same recurrence for another sum, the formula of Le without its first factor. -/
theorem one_sub_mul_sum_prod (a : R) (n : ℕ) :
    (1 - a ^ (n + 2)) * ∑ k ∈ Finset.range (n + 2),
        a ^ ((n + 2) * k) * ∏ i ∈ Finset.range k, (1 - a ^ (n + 1 - i)) =
      1 - a ^ (2 * n + 3) - a ^ (3 * n + 4) * (1 - a ^ (n + 1)) * ∑ k ∈ Finset.range (n + 1),
        a ^ ((n + 1) * k) * ∏ i ∈ Finset.range k, (1 - a ^ (n - i)) := by
  have key := Finset.sum_range_sub (fun k => a ^ ((n + 2) * k) *
    ∏ i ∈ Finset.range k, (1 - a ^ (n + 1 - i))) (n + 2)
  have h0 : ∏ i ∈ Finset.range (n + 2), (1 - a ^ (n + 1 - i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self (n + 1))) (by simp)
  rw [h0] at key
  have h1 : ∑ k ∈ Finset.range (n + 2),
      a ^ ((n + 1) * k) * ∏ i ∈ Finset.range k, (1 - a ^ (n + 1 - i)) =
        1 + a ^ (n + 1) * (1 - a ^ (n + 1)) * ∑ k ∈ Finset.range (n + 1),
          a ^ ((n + 1) * k) * ∏ i ∈ Finset.range k, (1 - a ^ (n - i)) := by
    rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.prod_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      ring
  have h2 : ∑ k ∈ Finset.range (n + 2), (a ^ ((n + 2) * (k + 1)) *
      ∏ i ∈ Finset.range (k + 1), (1 - a ^ (n + 1 - i)) -
        a ^ ((n + 2) * k) * ∏ i ∈ Finset.range k, (1 - a ^ (n + 1 - i))) =
      (a ^ (n + 2) - 1) * ∑ k ∈ Finset.range (n + 2),
        a ^ ((n + 2) * k) * ∏ i ∈ Finset.range k, (1 - a ^ (n + 1 - i)) -
      a ^ (2 * n + 3) * ∑ k ∈ Finset.range (n + 2),
        a ^ ((n + 1) * k) * ∏ i ∈ Finset.range k, (1 - a ^ (n + 1 - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h3 : a ^ (n + 1 - k) * a ^ k = a ^ (n + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
    rw [Finset.prod_range_succ]
    linear_combination (-a ^ ((n + 1) * k) * a ^ (n + 2) *
      ∏ i ∈ Finset.range k, (1 - a ^ (n + 1 - i))) * h3
  rw [h2, h1] at key
  simp at key
  linear_combination -key

/-- The cyclotomic formula under a homomorphism of rings. -/
theorem map_leftTrefoilSum {S : Type*} [CommRing S] (f : R →+* S) (q : Rˣ) (n : ℕ) :
    f (leftTrefoilSum q n) = leftTrefoilSum (Units.map (f : R →* S) q) n := by
  have h1 : Units.map (f : R →* S) q ^ (n + 1) = Units.map (f : R →* S) (q ^ (n + 1)) :=
    (map_pow _ _ _).symm
  have h2 : Units.map (f : R →* S) q ^ (1 - n : ℤ) = Units.map (f : R →* S) (q ^ (1 - n : ℤ)) :=
    (map_zpow _ _ _).symm
  simp only [leftTrefoilSum, Ring.qPochhammer, h1, h2, Units.coe_map, MonoidHom.coe_coe]
  simp only [map_sum, map_mul, map_pow f, map_prod, map_sub, map_one]

/-- **Le's formula** for the coloured Jones polynomials of the trefoil gives the same value. -/
theorem leftTrefoilSum_eq_sum_prod (q : Rˣ) (n : ℕ) :
    leftTrefoilSum q (n + 1) = (q : R) ^ n * ∑ k ∈ Finset.range (n + 1),
      (q : R) ^ ((n + 1) * k) * ∏ i ∈ Finset.range k, (1 - (q : R) ^ (n - i)) := by
  have key : ∀ n, leftTrefoilSum (isUnit_T (R := ℤ) 1).unit (n + 1) =
      (T 1 : ℤ[T;T⁻¹]) ^ n * ∑ k ∈ Finset.range (n + 1),
        (T 1 : ℤ[T;T⁻¹]) ^ ((n + 1) * k) *
          ∏ i ∈ Finset.range k, (1 - (T 1 : ℤ[T;T⁻¹]) ^ (n - i)) := by
    intro n
    induction n with
    | zero => simp [leftTrefoilSum_one]
    | succ n ih =>
      have h0 : 1 - (T 1 : ℤ[T;T⁻¹]) ^ (n + 2) ≠ 0 := by
        intro h
        have h' := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) h
        rw [T_pow, ← T_zero] at h'
        simp [T_apply] at h'
        omega
      refine mul_left_cancel₀ h0 ?_
      have h1 := one_sub_mul_leftTrefoilSum (isUnit_T (R := ℤ) 1).unit n
      have h2 := one_sub_mul_sum_prod (T 1 : ℤ[T;T⁻¹]) n
      rw [ih, IsUnit.unit_spec] at h1
      rw [h1]
      linear_combination (-(T 1 : ℤ[T;T⁻¹]) ^ (n + 1)) * h2
  have h := congrArg (eval₂ (Int.castRingHom R) q) (key n)
  have hq : Units.map (eval₂ (Int.castRingHom R) q : ℤ[T;T⁻¹] →* R)
      (isUnit_T (R := ℤ) 1).unit = q := by
    ext
    simp
  rw [map_leftTrefoilSum, hq] at h
  rw [h]
  simp only [map_mul, map_sum, map_pow, map_prod, map_sub, map_one, eval₂_T, zpow_one]

/-- **The right-handed trefoil**: its coloured Jones function at `t` is the sum at `q = t ^ (-4)`,
with the quantum integer as its value on the unknot. -/
theorem jonesFunction_trefoil_eq (t : Rˣ) (n : ℕ) :
    JonesFunction.trefoil t (n + 1 : ℕ) =
      QuantumGroup.qInt (t ^ 2) (n + 1 : ℕ) * leftTrefoilSum (t ^ (-4 : ℤ)) (n + 1) := by
  have h : ∀ m : ℕ, ((t ^ (-4 : ℤ) : Rˣ) : R) ^ m = ((t ^ (-4 * m : ℤ) : Rˣ) : R) := fun m => by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  rw [leftTrefoilSum_eq_sum_prod, JonesFunction.trefoil, Int.natAbs_natCast, Nat.abs_cast,
    mul_left_comm, mul_assoc]
  congr 1
  rw [h, show (4 - 4 * ((n + 1 : ℕ) : ℤ)) = -4 * n by push_cast; ring]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h, show (-(4 * k * ((n + 1 : ℕ) : ℤ))) = -4 * ((n + 1) * k : ℕ) by push_cast; ring]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [h, Nat.cast_sub (by have := Finset.mem_range.1 hk; have := Finset.mem_range.1 hi; omega)]
  congr 4
  push_cast
  ring

end Published3
