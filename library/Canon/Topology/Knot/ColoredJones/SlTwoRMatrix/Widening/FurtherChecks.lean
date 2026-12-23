import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.Sanity

namespace QuantumSlTwo

open scoped TensorProduct

/-- The falling factorial splits: `{m}_{p+q} = {m}_p {m - p}_q` for natural `p, q`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem qFalling_add (m : ℤ) (p q : ℕ) :
    qFalling m ((p : ℤ) + q) = qFalling m p * qFalling (m - p) q := by
  rw [qFalling, qFalling, qFalling, if_pos (by positivity), if_pos (by positivity),
    if_pos (by positivity), show ((p : ℤ) + q).toNat = p + q by omega, Int.toNat_natCast,
    Int.toNat_natCast, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

/-- The diagonal term of `B₋(n₂, n₁) B₊(n₁, n₂)`: `f₋(n₂, n₁; b, a, 0) f₊(n₁, n₂; a, b, 0) = 1`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem fMinus_zero_mul_fPlus_zero (n₁ n₂ a b : ℤ) :
    fMinus n₂ n₁ b a 0 * fPlus n₁ n₂ a b 0 = 1 := by
  simp only [fMinus, fPlus, qBinom, qFalling, le_refl, if_true, Int.toNat_zero,
    Finset.range_zero, Finset.prod_empty, div_one, mul_one, zpow_zero, one_mul]
  rw [← zpow_add₀ RatFunc.X_ne_zero]
  convert zpow_zero (RatFunc.X : RatFunc ℚ) using 2
  ring

/-- The falling factorial peeled from the front: `{m}_{k+1} = {m} {m - 1}_k`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem qFalling_succ (m : ℤ) (k : ℕ) :
    qFalling m ((k : ℤ) + 1) = qBracket m * qFalling (m - 1) k := by
  rw [qFalling, qFalling, if_pos (by positivity), if_pos (by positivity),
    show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast, Finset.prod_range_succ']
  rw [mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring

/-- The falling factorial peeled from the back: `{m}_{k+1} = {m}_k {m - k}`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem qFalling_succ' (m : ℤ) (k : ℕ) :
    qFalling m ((k : ℤ) + 1) = qFalling m k * qBracket (m - k) := by
  rw [qFalling, qFalling, if_pos (by positivity), if_pos (by positivity),
    show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast, Finset.prod_range_succ]

/-- `{n}_k ≠ 0` for natural `k ≤ n`: each bracket `{n - i}`, `i < k`, has a positive argument.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem qFalling_ne_zero (n k : ℕ) (hk : k ≤ n) : qFalling n k ≠ 0 := by
  rw [qFalling, if_pos (by positivity), Int.toNat_natCast, Finset.prod_ne_zero_iff]
  intro i hi
  rw [Finset.mem_range] at hi
  have h := Sanity.qBracket_ne_zero (n - i) (by omega)
  rwa [Nat.cast_sub (by omega)] at h

/-- `[n choose k] = 0` at `k = n + 1` for natural `n`: `{n}_{n+1}` has the factor `{0} = 0`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem qBinom_self_succ (n : ℕ) : qBinom n ((n : ℤ) + 1) = 0 := by
  rw [qBinom, qFalling_succ', sub_self]
  simp [qBracket]

/-- The q-Pascal rule `[n choose k+1] = v^{-(k+1)} [n-1 choose k+1] + v^{n-k-1} [n-1 choose k]`,
`v = X²`, for every integer `n`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem qBinom_succ (n : ℤ) (k : ℕ) :
    qBinom n ((k : ℤ) + 1) = RatFunc.X ^ (-(2 * ((k : ℤ) + 1))) * qBinom (n - 1) ((k : ℤ) + 1) +
      RatFunc.X ^ (2 * (n - ((k : ℤ) + 1))) * qBinom (n - 1) k := by
  have hD : qFalling (k : ℤ) k ≠ 0 := qFalling_ne_zero k k le_rfl
  have hB : qBracket ((k : ℤ) + 1) ≠ 0 := by
    exact_mod_cast Sanity.qBracket_ne_zero (k + 1) k.succ_pos
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [qBinom, qBinom, qBinom, qFalling_succ n, qFalling_succ' (n - 1), qFalling_succ ((k : ℤ) + 1),
    add_sub_cancel_right]
  have e : ∀ t : ℤ, RatFunc.X ^ (2 * t) = ((RatFunc.X : RatFunc ℚ) ^ 2) ^ t := fun t => by
    rw [zpow_mul]; norm_cast
  have e' : ∀ t : ℤ, RatFunc.X ^ (-(2 * t)) = ((RatFunc.X : RatFunc ℚ) ^ 2) ^ (-t) := fun t => by
    rw [← e, neg_mul_eq_mul_neg]
  have hw : (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 0 := pow_ne_zero _ hX
  have key : qBracket n = RatFunc.X ^ (-(2 * ((k : ℤ) + 1))) * qBracket (n - ((k : ℤ) + 1)) +
      RatFunc.X ^ (2 * (n - ((k : ℤ) + 1))) * qBracket ((k : ℤ) + 1) := by
    simp only [qBracket, e, e', zpow_neg, zpow_sub₀ hw, neg_sub]
    have hwn : ((RatFunc.X : RatFunc ℚ) ^ 2) ^ n ≠ 0 := zpow_ne_zero _ hw
    have hwk : ((RatFunc.X : RatFunc ℚ) ^ 2) ^ ((k : ℤ) + 1) ≠ 0 := zpow_ne_zero _ hw
    field_simp
    ring
  rw [show n - 1 - (k : ℤ) = n - ((k : ℤ) + 1) by ring, key]
  field_simp

/-- The alternating sum `∑_{k=0}^{m+1} (-1)^k v^{-k m} [m+1 choose k] = 0`, `v = X²`: the sum
that the off-diagonal entries of `B₋(n₂, n₁) B₊(n₁, n₂)` reduce to.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem sum_alternating_qBinom (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), (-1 : RatFunc ℚ) ^ (k : ℤ) * RatFunc.X ^ (-(2 * (k : ℤ) * m)) *
      qBinom ((m : ℤ) + 1) k = 0 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  set g : ℕ → RatFunc ℚ := fun k =>
    (-1 : RatFunc ℚ) ^ (k : ℤ) * RatFunc.X ^ (-(2 * (k : ℤ) * ((m : ℤ) + 1))) * qBinom m k
  have step : ∀ k ∈ Finset.range (m + 1),
      (-1 : RatFunc ℚ) ^ ((k + 1 : ℕ) : ℤ) * RatFunc.X ^ (-(2 * ((k + 1 : ℕ) : ℤ) * m)) *
        qBinom ((m : ℤ) + 1) ((k + 1 : ℕ) : ℤ) = g (k + 1) - g k := by
    intro k _
    simp only [g, Nat.cast_add, Nat.cast_one]
    rw [qBinom_succ, add_sub_cancel_right]
    have h1 : RatFunc.X ^ (-(2 * ((k : ℤ) + 1) * m)) * RatFunc.X ^ (-(2 * ((k : ℤ) + 1))) =
        (RatFunc.X : RatFunc ℚ) ^ (-(2 * ((k : ℤ) + 1) * ((m : ℤ) + 1))) := by
      rw [← zpow_add₀ hX]; ring_nf
    have h2 : RatFunc.X ^ (-(2 * ((k : ℤ) + 1) * m)) *
          RatFunc.X ^ (2 * ((m : ℤ) + 1 - ((k : ℤ) + 1))) =
        (RatFunc.X : RatFunc ℚ) ^ (-(2 * (k : ℤ) * ((m : ℤ) + 1))) := by
      rw [← zpow_add₀ hX]; ring_nf
    have h3 : (-1 : RatFunc ℚ) ^ ((k : ℤ) + 1) = -(-1 : RatFunc ℚ) ^ (k : ℤ) := by
      rw [zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_one, mul_neg_one]
    rw [h3]
    linear_combination (-(-1 : RatFunc ℚ) ^ (k : ℤ) * qBinom m ((k : ℤ) + 1)) * h1 +
      (-(-1 : RatFunc ℚ) ^ (k : ℤ) * qBinom m k) * h2
  rw [Finset.sum_range_succ', Finset.sum_congr rfl step, Finset.sum_range_sub]
  simp only [g]
  push_cast
  rw [qBinom_self_succ]
  simp

/-- The term of shift `k` of the entry of `B₋(n₂, n₁) B₊(n₁, n₂)` of total shift `j = k + i`:
`f₋(n₂, n₁; b + k, a - k, i) f₊(n₁, n₂; a, b, k)` is a factor free of `k` times
`(-1)^k v^{-k(j-1)} [j choose k]`, `v = X²`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem fMinus_mul_fPlus (n₁ n₂ a b : ℤ) (k i : ℕ) :
    fMinus n₂ n₁ (b + k) (a - k) i * fPlus n₁ n₂ a b k =
      RatFunc.X ^ ((n₂ - 1 - 2 * b - 2 * ((k : ℤ) + i)) * (n₁ - 1 - 2 * a + 2 * ((k : ℤ) + i)) +
          ((k : ℤ) + i) * ((k : ℤ) + i - 1) - (n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b)) *
        qFalling (n₁ - 1 + ((k : ℤ) + i) - a) ((k : ℤ) + i) *
        qBinom (b + ((k : ℤ) + i)) ((k : ℤ) + i) *
        ((-1) ^ (k : ℤ) * RatFunc.X ^ (-(2 * (k : ℤ) * ((k : ℤ) + i - 1))) *
          qBinom ((k : ℤ) + i) k) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hF : qFalling (n₁ - 1 + ((k : ℤ) + i) - a) ((k : ℤ) + i) =
      qFalling (n₁ - 1 + i - (a - k)) i * qFalling (n₁ - 1 + k - a) k := by
    have h := qFalling_add (n₁ - 1 + i - (a - k)) i k
    rw [show n₁ - 1 + (i : ℤ) - (a - k) - i = n₁ - 1 + k - a by ring] at h
    rw [← h]
    congr 1 <;> ring
  have hik : qFalling (i : ℤ) i ≠ 0 := qFalling_ne_zero i i le_rfl
  have hkk : qFalling (k : ℤ) k ≠ 0 := qFalling_ne_zero k k le_rfl
  have hki : qFalling ((k : ℤ) + i) k ≠ 0 := by
    have h := qFalling_ne_zero (k + i) k (by omega)
    push_cast at h
    exact h
  have hB : qBinom (b + ((k : ℤ) + i)) ((k : ℤ) + i) * qBinom ((k : ℤ) + i) k =
      qBinom (b + k + i) i * qBinom (b + k) k := by
    have h1 : qFalling (b + ((k : ℤ) + i)) ((k : ℤ) + i) =
        qFalling (b + k + i) i * qFalling (b + k) k := by
      have h := qFalling_add (b + k + i) i k
      rw [show b + (k : ℤ) + i - i = b + k by ring] at h
      rw [← h]
      congr 1 <;> ring
    have h2 : qFalling ((k : ℤ) + i) ((k : ℤ) + i) =
        qFalling ((k : ℤ) + i) k * qFalling (i : ℤ) i := by
      have h := qFalling_add ((k : ℤ) + i) k i
      rwa [show (k : ℤ) + i - k = i by ring] at h
    rw [qBinom, qBinom, qBinom, qBinom, h1, h2]
    field_simp
  have hXe : RatFunc.X ^ ((n₂ - 1 - 2 * (b + k) - 2 * i) * (n₁ - 1 - 2 * (a - k) + 2 * i) +
        (i : ℤ) * ((i : ℤ) - 1)) *
      RatFunc.X ^ (-((n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b) + (k : ℤ) * ((k : ℤ) - 1))) =
      RatFunc.X ^ ((n₂ - 1 - 2 * b - 2 * ((k : ℤ) + i)) * (n₁ - 1 - 2 * a + 2 * ((k : ℤ) + i)) +
          ((k : ℤ) + i) * ((k : ℤ) + i - 1) - (n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b)) *
        (RatFunc.X : RatFunc ℚ) ^ (-(2 * (k : ℤ) * ((k : ℤ) + i - 1))) := by
    rw [← zpow_add₀ hX, ← zpow_add₀ hX]
    congr 1
    ring
  rw [fMinus, fPlus, hF]
  linear_combination ((-1) ^ (k : ℤ) * qBinom (b + k + i) i * qBinom (b + k) k *
      qFalling (n₁ - 1 + i - (a - k)) i * qFalling (n₁ - 1 + k - a) k) * hXe -
    ((-1) ^ (k : ℤ) * qFalling (n₁ - 1 + i - (a - k)) i * qFalling (n₁ - 1 + k - a) k *
      RatFunc.X ^ ((n₂ - 1 - 2 * b - 2 * ((k : ℤ) + i)) * (n₁ - 1 - 2 * a + 2 * ((k : ℤ) + i)) +
          ((k : ℤ) + i) * ((k : ℤ) + i - 1) - (n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b)) *
        (RatFunc.X : RatFunc ℚ) ^ (-(2 * (k : ℤ) * ((k : ℤ) + i - 1)))) * hB

/-- `[n choose k] = 0` for `k < 0`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem qBinom_of_neg (n k : ℤ) (hk : k < 0) : qBinom n k = 0 := by
  simp [qBinom, qFalling, not_le.2 hk]

/-- An entry `B₊(n₁, n₂)^{c,d}_{a,b}` that is not `0` has `a + b = c + d` and `b ≤ c`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem braidingCoeff_true_ne_zero {n₁ n₂ a b c d : ℕ}
    (h : braidingCoeff true n₁ n₂ a b c d ≠ 0) : a + b = c + d ∧ b ≤ c := by
  by_cases h1 : a + b = c + d
  · refine ⟨h1, ?_⟩
    by_contra hc
    apply h
    rw [braidingCoeff, if_pos h1, if_pos rfl, fPlus, qBinom_of_neg _ _ (by omega)]
    simp
  · exact absurd (by rw [braidingCoeff, if_neg h1]) h

/-- An entry `B₋(n₂, n₁)^{a',b'}_{c,d}` that is not `0` has `c + d = a' + b'` and `a' ≤ d`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem braidingCoeff_false_ne_zero {n₁ n₂ c d a' b' : ℕ}
    (h : braidingCoeff false n₂ n₁ c d a' b' ≠ 0) : c + d = a' + b' ∧ a' ≤ d := by
  by_cases h1 : c + d = a' + b'
  · refine ⟨h1, ?_⟩
    by_contra hc
    apply h
    simp only [braidingCoeff, h1, ↓reduceIte, Bool.false_eq_true]
    rw [fMinus, qBinom_of_neg _ _ (by omega)]
    simp
  · exact absurd (by rw [braidingCoeff, if_neg h1]) h

/-- The entry of `B₋(n₂, n₁) B₊(n₁, n₂)` at the input `(a, b)` and the output `(a', b')`, as a sum
over the basis of `V(n₂) ⊗ V(n₁)`, is `δ_{a',a} δ_{b',b}`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem sum_braidingCoeff_false_mul_true (n₁ n₂ a b a' b' : ℕ) (ha : a < n₁) (hb' : b' < n₂) :
    ∑ x : Fin n₂ × Fin n₁, braidingCoeff false n₂ n₁ x.1 x.2 a' b' *
        braidingCoeff true n₁ n₂ a b x.1 x.2 = if a' = a ∧ b' = b then 1 else 0 := by
  by_cases hgood : a' + b' = a + b ∧ b ≤ b'
  · obtain ⟨hs, hb⟩ := hgood
    obtain ⟨j, rfl⟩ : ∃ j, b' = b + j := ⟨b' - b, by omega⟩
    have key : ∑ x : Fin n₂ × Fin n₁, braidingCoeff false n₂ n₁ x.1 x.2 a' (b + j) *
        braidingCoeff true n₁ n₂ a b x.1 x.2 = ∑ k ∈ Finset.range (j + 1),
          braidingCoeff false n₂ n₁ (b + k) (a - k) a' (b + j) *
            braidingCoeff true n₁ n₂ a b (b + k) (a - k) := by
      symm
      refine Finset.sum_bij_ne_zero
        (fun k hk _ => ((⟨b + k, by simp at hk; omega⟩ : Fin n₂), (⟨a - k, by omega⟩ : Fin n₁)))
        (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
      · intro k₁ hk₁ _ k₂ hk₂ _ h
        simp only [Prod.ext_iff, Fin.ext_iff] at h
        omega
      · rintro ⟨c, d⟩ _ hne
        dsimp only at hne
        obtain ⟨h1, h2⟩ := braidingCoeff_false_ne_zero (left_ne_zero_of_mul hne)
        obtain ⟨h3, h4⟩ := braidingCoeff_true_ne_zero (right_ne_zero_of_mul hne)
        refine ⟨(c : ℕ) - b, by simp; omega, ?_, ?_⟩
        · rw [show b + ((c : ℕ) - b) = c by omega, show a - ((c : ℕ) - b) = d by omega]
          exact hne
        · simp only [Prod.ext_iff, Fin.ext_iff]
          omega
    have hterm : ∀ k ∈ Finset.range (j + 1),
        braidingCoeff false n₂ n₁ (b + k) (a - k) a' (b + j) *
            braidingCoeff true n₁ n₂ a b (b + k) (a - k) =
          fMinus n₂ n₁ ((b : ℤ) + k) ((a : ℤ) - k) ((j - k : ℕ) : ℤ) *
            fPlus n₁ n₂ (a : ℤ) (b : ℤ) (k : ℤ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [braidingCoeff, show a + b = b + k + (a - k) by omega,
        show b + k + (a - k) = a' + (b + j) by omega, ↓reduceIte, Bool.false_eq_true]
      have e1 : ((b + k : ℕ) : ℤ) = (b : ℤ) + k := by push_cast; ring
      have e2 : ((a - k : ℕ) : ℤ) = (a : ℤ) - k := by omega
      have e3 : (a : ℤ) - k - a' = ((j - k : ℕ) : ℤ) := by omega
      simp only [e1, e2, e3, add_sub_cancel_left]
    rw [key, Finset.sum_congr rfl hterm]
    rcases j with _ | m
    · simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, sub_zero, add_zero,
        show a' = a by omega, and_self, ↓reduceIte]
      exact fMinus_zero_mul_fPlus_zero _ _ _ _
    · rw [if_neg (by omega)]
      have hsum : ∀ k ∈ Finset.range (m + 1 + 1),
          fMinus n₂ n₁ ((b : ℤ) + k) ((a : ℤ) - k) ((m + 1 - k : ℕ) : ℤ) *
              fPlus n₁ n₂ (a : ℤ) (b : ℤ) (k : ℤ) =
            RatFunc.X ^ (((n₂ : ℤ) - 1 - 2 * b - 2 * ((m : ℤ) + 1)) *
                ((n₁ : ℤ) - 1 - 2 * a + 2 * ((m : ℤ) + 1)) +
                ((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) -
                ((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b)) *
              qFalling ((n₁ : ℤ) - 1 + ((m : ℤ) + 1) - a) ((m : ℤ) + 1) *
              qBinom ((b : ℤ) + ((m : ℤ) + 1)) ((m : ℤ) + 1) *
            ((-1) ^ (k : ℤ) * RatFunc.X ^ (-(2 * (k : ℤ) * m)) * qBinom ((m : ℤ) + 1) k) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [fMinus_mul_fPlus]
        have e : (k : ℤ) + ((m + 1 - k : ℕ) : ℤ) = (m : ℤ) + 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [e, show (m : ℤ) + 1 - 1 = m by ring]
      rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, sum_alternating_qBinom, mul_zero]
  · rw [if_neg]
    · refine Finset.sum_eq_zero fun ⟨c, d⟩ _ => ?_
      by_contra hne
      dsimp only at hne
      obtain ⟨h1, h2⟩ := braidingCoeff_false_ne_zero (left_ne_zero_of_mul hne)
      obtain ⟨h3, h4⟩ := braidingCoeff_true_ne_zero (right_ne_zero_of_mul hne)
      exact hgood ⟨by omega, by omega⟩
    · rintro ⟨rfl, rfl⟩
      exact hgood ⟨rfl, le_rfl⟩

/-- `B₋(n₂, n₁) ∘ B₊(n₁, n₂) = id` on `V(n₁) ⊗ V(n₂)` for all colours `n₁, n₂`: the inverse of
`B₊(n₁, n₂)` has the type of `B₋(n₂, n₁)`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem braiding_false_comp_braiding_true_d9 (n₁ n₂ : ℕ) :
    braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂ = LinearMap.id := by
  apply (LinearMap.toMatrix ((weightBasis (RatFunc ℚ) n₁).tensorProduct (weightBasis _ n₂))
    ((weightBasis (RatFunc ℚ) n₁).tensorProduct (weightBasis _ n₂))).injective
  rw [LinearMap.toMatrix_comp _ ((weightBasis (RatFunc ℚ) n₂).tensorProduct (weightBasis _ n₁)),
    braiding, braiding, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin, LinearMap.toMatrix_id]
  ext ⟨a', b'⟩ ⟨a, b⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [sum_braidingCoeff_false_mul_true n₁ n₂ a b a' b' a.isLt b'.isLt]
  simp [Prod.ext_iff, Fin.ext_iff]

/-- `B₊(n₂, n₁) ∘ B₋(n₁, n₂) = id` on `V(n₁) ⊗ V(n₂)` for all colours `n₁, n₂`: from
`B₋(n₁, n₂) ∘ B₊(n₂, n₁) = id` and the equal dimensions of `V(n₁) ⊗ V(n₂)` and `V(n₂) ⊗ V(n₁)`.
Catalogue: qt-con-braiding-operators-b-n1-n2-b-n1-n2. -/
theorem braiding_true_comp_braiding_false_d9 (n₁ n₂ : ℕ) :
    braiding true n₂ n₁ ∘ₗ braiding false n₁ n₂ = LinearMap.id := by
  have h := braiding_false_comp_braiding_true_d9 n₂ n₁
  have hinj : Function.Injective (braiding true n₂ n₁) := by
    intro x y hxy
    have := congrArg (braiding false n₁ n₂) hxy
    simpa [← LinearMap.comp_apply, h] using this
  have hdim : Module.finrank (RatFunc ℚ)
        (WeightRep (RatFunc ℚ) n₂ ⊗[RatFunc ℚ] WeightRep (RatFunc ℚ) n₁) =
      Module.finrank (RatFunc ℚ)
        (WeightRep (RatFunc ℚ) n₁ ⊗[RatFunc ℚ] WeightRep (RatFunc ℚ) n₂) := by
    simp [Module.finrank_tensorProduct, mul_comm]
  have hsurj : Function.Surjective (braiding true n₂ n₁) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := hsurj x
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.comp_apply (braiding false n₁ n₂), h,
    LinearMap.id_apply]

end QuantumSlTwo
