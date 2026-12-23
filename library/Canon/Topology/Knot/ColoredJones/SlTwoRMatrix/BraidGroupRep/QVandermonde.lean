import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.QBinomial

noncomputable section

namespace QBinomial

open QuantumSlTwo

/-- q-Pascal (the module's form) through `v = X²`:
`[n+1 choose k] = v^k [n choose k] + v^{-(n+1-k)} [n choose k-1]`. -/
theorem qBinom_add_one_v (n k : ℤ) :
    qBinom (n + 1) k = vv ^ k * qBinom n k + vv ^ (-(n + 1 - k)) * qBinom n (k - 1) := by
  rw [qBinom_add_one, X_zpow_two_mul, ← mul_neg, X_zpow_two_mul]

/-- q-Pascal (mirror form) through `v = X²`:
`[n+1 choose k] = v^{-k} [n choose k] + v^{n+1-k} [n choose k-1]`. -/
theorem qBinom_add_one_v' (n k : ℤ) :
    qBinom (n + 1) k = vv ^ (-k) * qBinom n k + vv ^ (n + 1 - k) * qBinom n (k - 1) := by
  rw [qBinom_add_one', X_zpow_two_mul, ← mul_neg, X_zpow_two_mul]

/-- Regrouping two powers of `v` in a product of four factors. -/
theorem vv_term_eq {a b c d : ℤ} (h : a + b = c + d) (x y : RatFunc ℚ) :
    vv ^ a * (vv ^ b * x) * y = vv ^ c * (vv ^ d * x * y) := by
  rw [← mul_assoc, ← zpow_add₀ vv_ne_zero, h, zpow_add₀ vv_ne_zero]
  ring

/-- q-Chu–Vandermonde, for natural `m` and all integers `n, k`:
`[m+n choose k] = ∑_{j=0}^{m} v^{m(k-j) - nj} [m choose j] [n choose k-j]`, `v = X²`. -/
theorem qBinom_vandermonde (m : ℕ) (n k : ℤ) :
    qBinom ((m : ℤ) + n) k = ∑ j ∈ Finset.range (m + 1),
      vv ^ ((m : ℤ) * (k - j) - n * j) * qBinom m j * qBinom n (k - j) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℤ) + n = ((m : ℤ) + n) + 1 := by push_cast; ring
    have hP : ∀ j : ℕ, qBinom ((m + 1 : ℕ) : ℤ) j =
        vv ^ (j : ℤ) * qBinom m j + vv ^ (-((m : ℤ) + 1 - j)) * qBinom m ((j : ℤ) - 1) := by
      intro j
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, qBinom_add_one_v]
    rw [e, qBinom_add_one_v, ih k, ih (k - 1), Finset.mul_sum, Finset.mul_sum]
    symm
    simp_rw [hP, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (m + 1),
        qBinom_eq_zero_of_lt (n := (m : ℤ)) (k := ((m + 1 : ℕ) : ℤ)) (by positivity)
          (by push_cast; omega)]
      simp only [mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact vv_term_eq (by push_cast; ring) _ _
    · rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.cast_zero, zero_sub, qBinom_of_neg (show (-1 : ℤ) < 0 by norm_num),
        mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [show (i : ℤ) + 1 - 1 = i by ring, show k - ((i : ℤ) + 1) = k - 1 - i by ring]
      exact vv_term_eq (by ring) _ _

/-- The alternating sum `S(m, t) = ∑_{j=0}^{m} (-1)^j v^{tj} [m choose j]`, `v = X²`. -/
def altSum (m : ℕ) (t : ℤ) : RatFunc ℚ :=
  ∑ j ∈ Finset.range (m + 1), (-1) ^ j * vv ^ (t * j) * qBinom m j

/-- `S(0, t) = 1`. -/
@[simp] theorem altSum_zero (t : ℤ) : altSum 0 t = 1 := by simp [altSum]

/-- The recursion of the alternating sum from the mirror q-Pascal rule:
`S(m+1, t) = (1 - v^{m+t}) S(m, t-1)`. -/
theorem altSum_succ (m : ℕ) (t : ℤ) :
    altSum (m + 1) t = (1 - vv ^ ((m : ℤ) + t)) * altSum m (t - 1) := by
  have hv := vv_ne_zero
  have hP : ∀ j : ℕ, qBinom ((m + 1 : ℕ) : ℤ) j =
      vv ^ (-(j : ℤ)) * qBinom m j + vv ^ ((m : ℤ) + 1 - j) * qBinom m ((j : ℤ) - 1) := by
    intro j
    rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, qBinom_add_one_v']
  rw [altSum, altSum, sub_mul, one_mul, Finset.mul_sum]
  simp_rw [hP, mul_add, Finset.sum_add_distrib]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.sum_range_succ,
      qBinom_eq_zero_of_lt (n := (m : ℤ)) (k := ((m + 1 : ℕ) : ℤ)) (by positivity)
        (by push_cast; omega)]
    simp only [mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : vv ^ (t * (j : ℤ)) * vv ^ (-(j : ℤ)) = vv ^ ((t - 1) * j) := by
      rw [← zpow_add₀ hv]
      congr 1
      ring
    linear_combination ((-1 : RatFunc ℚ) ^ j * qBinom m j) * h
  · rw [Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.cast_zero, zero_sub, qBinom_of_neg (show (-1 : ℤ) < 0 by norm_num),
      mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [show (i : ℤ) + 1 - 1 = i by ring, pow_succ]
    have h : vv ^ (t * ((i : ℤ) + 1)) * vv ^ ((m : ℤ) + 1 - (i + 1)) =
        vv ^ ((m : ℤ) + t) * vv ^ ((t - 1) * i) := by
      rw [← zpow_add₀ hv, ← zpow_add₀ hv]
      congr 1
      ring
    linear_combination (-(-1 : RatFunc ℚ) ^ i * qBinom m i) * h

/-- The recursion of the alternating sum from the module's q-Pascal rule:
`S(m+1, t) = (1 - v^{t-m}) S(m, t+1)`. -/
theorem altSum_succ' (m : ℕ) (t : ℤ) :
    altSum (m + 1) t = (1 - vv ^ (t - m)) * altSum m (t + 1) := by
  have hv := vv_ne_zero
  have hP : ∀ j : ℕ, qBinom ((m + 1 : ℕ) : ℤ) j =
      vv ^ (j : ℤ) * qBinom m j + vv ^ (-((m : ℤ) + 1 - j)) * qBinom m ((j : ℤ) - 1) := by
    intro j
    rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, qBinom_add_one_v]
  rw [altSum, altSum, sub_mul, one_mul, Finset.mul_sum]
  simp_rw [hP, mul_add, Finset.sum_add_distrib]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.sum_range_succ,
      qBinom_eq_zero_of_lt (n := (m : ℤ)) (k := ((m + 1 : ℕ) : ℤ)) (by positivity)
        (by push_cast; omega)]
    simp only [mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : vv ^ (t * (j : ℤ)) * vv ^ (j : ℤ) = vv ^ ((t + 1) * j) := by
      rw [← zpow_add₀ hv]
      congr 1
      ring
    linear_combination ((-1 : RatFunc ℚ) ^ j * qBinom m j) * h
  · rw [Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.cast_zero, zero_sub, qBinom_of_neg (show (-1 : ℤ) < 0 by norm_num),
      mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [show (i : ℤ) + 1 - 1 = i by ring, pow_succ]
    have h : vv ^ (t * ((i : ℤ) + 1)) * vv ^ (-((m : ℤ) + 1 - (i + 1))) =
        vv ^ (t - m) * vv ^ ((t + 1) * i) := by
      rw [← zpow_add₀ hv, ← zpow_add₀ hv]
      congr 1
      ring
    linear_combination (-(-1 : RatFunc ℚ) ^ i * qBinom m i) * h

/-- Orthogonality, first normalisation: `∑_{k=0}^{m} (-1)^k v^{-k(m-1)} [m choose k] = δ_{m,0}`
with `v = X²`. -/
theorem altSum_neg_eq (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1) ^ k * vv ^ (-((m : ℤ) - 1) * k) * qBinom m k =
      if m = 0 then 1 else 0 := by
  rcases m with _ | m
  · simp
  · have h := altSum_succ m (-(((m + 1 : ℕ) : ℤ) - 1))
    rw [altSum] at h
    rw [h, if_neg (Nat.succ_ne_zero m)]
    push_cast
    simp

/-- Orthogonality, second normalisation: `∑_{k=0}^{m} (-1)^k v^{k(m-1)} [m choose k] = δ_{m,0}`
with `v = X²`. -/
theorem altSum_pos_eq (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1) ^ k * vv ^ (((m : ℤ) - 1) * k) * qBinom m k =
      if m = 0 then 1 else 0 := by
  rcases m with _ | m
  · simp
  · have h := altSum_succ' m (((m + 1 : ℕ) : ℤ) - 1)
    rw [altSum] at h
    rw [h, if_neg (Nat.succ_ne_zero m)]
    push_cast
    simp

end QBinomial

noncomputable section

namespace QBinomial

open QuantumSlTwo

/-- q-Chu–Vandermonde, mirror form, for natural `m` and all integers `n, k`:
`[m+n choose k] = ∑_{j=0}^{m} v^{-(m(k-j) - nj)} [m choose j] [n choose k-j]`, `v = X²`. -/
theorem qBinom_vandermonde' (m : ℕ) (n k : ℤ) :
    qBinom ((m : ℤ) + n) k = ∑ j ∈ Finset.range (m + 1),
      vv ^ (-((m : ℤ) * (k - j) - n * j)) * qBinom m j * qBinom n (k - j) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℤ) + n = ((m : ℤ) + n) + 1 := by push_cast; ring
    have hP : ∀ j : ℕ, qBinom ((m + 1 : ℕ) : ℤ) j =
        vv ^ (-(j : ℤ)) * qBinom m j + vv ^ ((m : ℤ) + 1 - j) * qBinom m ((j : ℤ) - 1) := by
      intro j
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, qBinom_add_one_v']
    rw [e, qBinom_add_one_v', ih k, ih (k - 1), Finset.mul_sum, Finset.mul_sum]
    symm
    simp_rw [hP, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (m + 1),
        qBinom_eq_zero_of_lt (n := (m : ℤ)) (k := ((m + 1 : ℕ) : ℤ)) (by positivity)
          (by push_cast; omega)]
      simp only [mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact vv_term_eq (by push_cast; ring) _ _
    · rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.cast_zero, zero_sub, qBinom_of_neg (show (-1 : ℤ) < 0 by norm_num),
        mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [show (i : ℤ) + 1 - 1 = i by ring, show k - ((i : ℤ) + 1) = k - 1 - i by ring]
      exact vv_term_eq (by ring) _ _

end QBinomial

noncomputable section

namespace QBinomial

open QuantumSlTwo

/-- Orthogonality in the normalisation of the entry of `B₋B₊`:
`∑_{k=0}^{m} (-1)^k X^{(m-k)(m-k-1) - k(k-1)} [m choose k] = δ_{m,0}`. -/
theorem orth_minus_plus (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1) ^ k *
      RatFunc.X ^ (((m : ℤ) - k) * ((m : ℤ) - k - 1) - (k : ℤ) * ((k : ℤ) - 1)) *
        qBinom m k = if m = 0 then 1 else 0 := by
  have hX := X_ne_zero'
  have h : ∀ k : ℕ, (-1 : RatFunc ℚ) ^ k *
      RatFunc.X ^ (((m : ℤ) - k) * ((m : ℤ) - k - 1) - (k : ℤ) * ((k : ℤ) - 1)) *
        qBinom m k = RatFunc.X ^ ((m : ℤ) * ((m : ℤ) - 1)) *
          ((-1) ^ k * vv ^ (-((m : ℤ) - 1) * k) * qBinom m k) := by
    intro k
    have e : (RatFunc.X : RatFunc ℚ) ^
        (((m : ℤ) - k) * ((m : ℤ) - k - 1) - (k : ℤ) * ((k : ℤ) - 1)) =
        RatFunc.X ^ ((m : ℤ) * ((m : ℤ) - 1)) * RatFunc.X ^ (2 * (-((m : ℤ) - 1) * k)) := by
      rw [← zpow_add₀ hX]
      ring_nf
    rw [e, X_zpow_two_mul]
    ring
  simp_rw [h, ← Finset.mul_sum, altSum_neg_eq]
  split_ifs with hm
  · subst hm
    simp
  · simp

/-- `(-1)^{m-l} = (-1)^m (-1)^l` for `l ≤ m`. -/
theorem neg_one_pow_sub {m l : ℕ} (h : l ≤ m) :
    (-1 : RatFunc ℚ) ^ (m - l) = (-1) ^ m * (-1) ^ l := by
  rw [← pow_add, show m + l = (m - l) + 2 * l by omega, pow_add, pow_mul]
  simp

/-- Orthogonality in the normalisation of the entry of `B₊B₋`:
`∑_{l=0}^{m} (-1)^{m-l} X^{l(l-1) - (m-l)(m-l-1)} [m choose l] = δ_{m,0}`. -/
theorem orth_plus_minus (m : ℕ) :
    ∑ l ∈ Finset.range (m + 1), (-1) ^ (m - l) *
      RatFunc.X ^ ((l : ℤ) * ((l : ℤ) - 1) - ((m : ℤ) - l) * ((m : ℤ) - l - 1)) *
        qBinom m l = if m = 0 then 1 else 0 := by
  have hX := X_ne_zero'
  have h : ∀ l ∈ Finset.range (m + 1), (-1 : RatFunc ℚ) ^ (m - l) *
      RatFunc.X ^ ((l : ℤ) * ((l : ℤ) - 1) - ((m : ℤ) - l) * ((m : ℤ) - l - 1)) *
        qBinom m l = (-1) ^ m * RatFunc.X ^ (-((m : ℤ) * ((m : ℤ) - 1))) *
          ((-1) ^ l * vv ^ (((m : ℤ) - 1) * l) * qBinom m l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [neg_one_pow_sub (by omega), ← X_zpow_two_mul]
    have e : (RatFunc.X : RatFunc ℚ) ^ ((l : ℤ) * ((l : ℤ) - 1) - ((m : ℤ) - l) * ((m : ℤ) - l - 1))
        = RatFunc.X ^ (-((m : ℤ) * ((m : ℤ) - 1))) * RatFunc.X ^ (2 * (((m : ℤ) - 1) * l)) := by
      rw [← zpow_add₀ hX]
      ring_nf
    rw [e]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, altSum_pos_eq]
  split_ifs with hm
  · subst hm
    simp
  · simp

/-- The trinomial revision: `[b+k choose k] [b+m choose m-k] = [b+m choose m] [m choose k]` for
`0 ≤ b` and `0 ≤ k ≤ m`. -/
theorem qBinom_mul_qBinom_rev {b k m : ℤ} (hb : 0 ≤ b) (hk : 0 ≤ k) (hkm : k ≤ m) :
    qBinom (b + k) k * qBinom (b + m) (m - k) = qBinom (b + m) m * qBinom m k := by
  rw [qBinom_eq_div hk (by omega), qBinom_eq_div (by omega) (by omega),
    qBinom_eq_div (by omega) (by omega), qBinom_eq_div hk hkm,
    show b + k - k = b by ring, show b + m - (m - k) = b + k by ring, show b + m - m = b by ring]
  have h1 := qFalling_self_ne_zero hk
  have h2 := qFalling_self_ne_zero hb
  have h3 := qFalling_self_ne_zero (show 0 ≤ m - k by omega)
  have h4 := qFalling_self_ne_zero (show 0 ≤ b + k by omega)
  have h5 := qFalling_self_ne_zero (show 0 ≤ m by omega)
  field_simp

/-- The two falling factorials of the entry multiply to one: `{N-m+k}_k {N}_{m-k} = {N}_m` for
`0 ≤ k ≤ m`. -/
theorem qFalling_mul_qFalling {N k m : ℤ} (hk : 0 ≤ k) (hkm : k ≤ m) :
    qFalling (N - m + k) k * qFalling N (m - k) = qFalling N m := by
  have h := qFalling_add N (m - k).toNat k.toNat
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hk, show m - k + k = m by ring] at h
  rw [h, mul_comm, show N - (m - k) = N - m + k by ring]

/-- The sum of the entry of `B₋B₊`, for `0 ≤ b` and every integer `N`:
`∑_{k=0}^{m} (-1)^k X^{(m-k)(m-k-1) - k(k-1)} [b+k choose k] [b+m choose m-k] {N-m+k}_k {N}_{m-k}
= δ_{m,0}`. -/
theorem entrySum_minus_plus {b : ℤ} (hb : 0 ≤ b) (N : ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1) ^ k *
      RatFunc.X ^ (((m : ℤ) - k) * ((m : ℤ) - k - 1) - (k : ℤ) * ((k : ℤ) - 1)) *
        qBinom (b + k) k * qBinom (b + m) ((m : ℤ) - k) *
          qFalling (N - m + k) k * qFalling N ((m : ℤ) - k) = if m = 0 then 1 else 0 := by
  have h : ∀ k ∈ Finset.range (m + 1), (-1 : RatFunc ℚ) ^ k *
      RatFunc.X ^ (((m : ℤ) - k) * ((m : ℤ) - k - 1) - (k : ℤ) * ((k : ℤ) - 1)) *
        qBinom (b + k) k * qBinom (b + m) ((m : ℤ) - k) *
          qFalling (N - m + k) k * qFalling N ((m : ℤ) - k) =
      qBinom (b + m) m * qFalling N m * ((-1) ^ k *
        RatFunc.X ^ (((m : ℤ) - k) * ((m : ℤ) - k - 1) - (k : ℤ) * ((k : ℤ) - 1)) *
          qBinom m k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← qFalling_mul_qFalling (N := N) (m := (m : ℤ)) (show (0 : ℤ) ≤ k by omega) (by omega),
      mul_assoc _ (qBinom (b + k) k), qBinom_mul_qBinom_rev hb (by omega) (by omega)]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, orth_minus_plus]
  split_ifs with hm
  · subst hm
    simp
  · simp

/-- The sum of the entry of `B₊B₋`, for `0 ≤ a` and every integer `N`:
`∑_{l=0}^{m} (-1)^{m-l} X^{l(l-1) - (m-l)(m-l-1)} [a+l choose l] [a+m choose m-l] {N-m+l}_l
{N}_{m-l} = δ_{m,0}`. -/
theorem entrySum_plus_minus {a : ℤ} (ha : 0 ≤ a) (N : ℤ) (m : ℕ) :
    ∑ l ∈ Finset.range (m + 1), (-1) ^ (m - l) *
      RatFunc.X ^ ((l : ℤ) * ((l : ℤ) - 1) - ((m : ℤ) - l) * ((m : ℤ) - l - 1)) *
        qBinom (a + l) l * qBinom (a + m) ((m : ℤ) - l) *
          qFalling (N - m + l) l * qFalling N ((m : ℤ) - l) = if m = 0 then 1 else 0 := by
  have h : ∀ l ∈ Finset.range (m + 1), (-1 : RatFunc ℚ) ^ (m - l) *
      RatFunc.X ^ ((l : ℤ) * ((l : ℤ) - 1) - ((m : ℤ) - l) * ((m : ℤ) - l - 1)) *
        qBinom (a + l) l * qBinom (a + m) ((m : ℤ) - l) *
          qFalling (N - m + l) l * qFalling N ((m : ℤ) - l) =
      qBinom (a + m) m * qFalling N m * ((-1) ^ (m - l) *
        RatFunc.X ^ ((l : ℤ) * ((l : ℤ) - 1) - ((m : ℤ) - l) * ((m : ℤ) - l - 1)) *
          qBinom m l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [← qFalling_mul_qFalling (N := N) (m := (m : ℤ)) (show (0 : ℤ) ≤ l by omega) (by omega),
      mul_assoc _ (qBinom (a + l) l), qBinom_mul_qBinom_rev ha (by omega) (by omega)]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, orth_plus_minus]
  split_ifs with hm
  · subst hm
    simp
  · simp

end QBinomial
