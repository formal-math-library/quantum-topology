import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Parameter

/-!
# Sums of products of brackets over a coset of `2ℤ`

With `u = a + 2 i` and `v = a + 2 k` a product `{x} {y}` with `x + y = u` is `C(u) - C(y - x)`,
where `C(z) = q^z + q^(-z)`. So a product of `n` such factors times `{u}` sums over `i < r` to zero
for `n + 1 < r`, and to `r {r a}` for `n + 1 = r`.
-/

noncomputable section

open Finset

namespace Canon

variable (r : ℕ)

/-- The number `q ^ x + q ^ (-x)`. -/
def qCosh (x : ℂ) : ℂ := qPow r x + qPow r (-x)

lemma qBracket_mul_qBracket (x y : ℂ) :
    qBracket r x * qBracket r y = qCosh r (x + y) - qCosh r (y - x) := by
  simp only [qBracket, qCosh, sub_mul, mul_sub, ← qPow_add]
  ring_nf

lemma qBracket_mul_qCosh (k u : ℂ) :
    qBracket r (k * u) * qCosh r u = qBracket r ((k + 1) * u) + qBracket r ((k - 1) * u) := by
  simp only [qBracket, qCosh, sub_mul, mul_add, ← qPow_add]
  ring_nf

variable {r}

lemma qPow_add_two_mul [r.AtLeastTwo] (x : ℂ) (n : ℤ) : qPow r (x + 2 * r * n) = qPow r x := by
  rw [qPow_add, (qPow_eq_one_iff (NeZero.ne r)).2 ⟨n, rfl⟩, mul_one]

lemma qPow_add_self [r.AtLeastTwo] (x : ℂ) : qPow r (x + r) = -qPow r x := by
  rw [qPow_add, qPow_self, mul_neg_one]

lemma qPow_sub_self [r.AtLeastTwo] (x : ℂ) : qPow r (x - r) = -qPow r x := by
  conv_rhs => rw [← sub_add_cancel x (r : ℂ), qPow_add_self, neg_neg]

lemma qBracket_add_self [r.AtLeastTwo] (x : ℂ) : qBracket r (x + r) = -qBracket r x := by
  rw [qBracket, qBracket, qPow_add_self, show -(x + r) = -x - r by ring, qPow_sub_self]
  ring

lemma qCosh_add_self [r.AtLeastTwo] (x : ℂ) : qCosh r (x + r) = -qCosh r x := by
  rw [qCosh, qCosh, qPow_add_self, show -(x + r) = -x - r by ring, qPow_sub_self]
  ring

/-- A sum of powers of `q²` over a period. -/
lemma sum_qPow_coset [r.AtLeastTwo] (K : ℤ) (a : ℂ) :
    ∑ i ∈ range r, qPow r (K * (a + 2 * i)) =
      if (r : ℤ) ∣ K then r * qPow r (K * a) else 0 := by
  have e : ∀ i : ℕ, qPow r (K * (a + 2 * i)) = qPow r (K * a) * qPow r (2 * K) ^ i := fun i => by
    rw [← qPow_nat_mul, ← qPow_add]; ring_nf
  simp only [e, ← Finset.mul_sum]
  split_ifs with h
  · obtain ⟨l, rfl⟩ := h
    rw [show qPow r (2 * ((r * l : ℤ) : ℂ)) = 1 from
      (qPow_eq_one_iff (NeZero.ne r)).2 ⟨l, by push_cast; ring⟩]
    simp [mul_comm]
  · have hne : qPow r (2 * (K : ℂ)) ≠ 1 := fun h1 => by
      obtain ⟨l, hl⟩ := (qPow_eq_one_iff (NeZero.ne r)).1 h1
      exact h ⟨l, by exact_mod_cast (show (K : ℂ) = r * l by linear_combination hl / 2)⟩
    have h1 : qPow r (2 * (K : ℂ)) ^ r = 1 := by
      rw [← qPow_nat_mul]; exact (qPow_eq_one_iff (NeZero.ne r)).2 ⟨K, by ring⟩
    rw [geom_sum_eq hne, h1, sub_self, zero_div, mul_zero]

lemma sum_qBracket_coset [r.AtLeastTwo] (k : ℕ) (hk : k ≤ r) (a : ℂ) :
    ∑ i ∈ range r, qBracket r (k * (a + 2 * i)) =
      if k = r then r * qBracket r (r * a) else 0 := by
  have e : ∀ i : ℕ, qBracket r (k * (a + 2 * i)) =
      qPow r (((k : ℤ) : ℂ) * (a + 2 * i)) - qPow r (((-k : ℤ) : ℂ) * (a + 2 * i)) := fun i => by
    rw [qBracket]; push_cast; ring_nf
  simp only [e, sum_sub_distrib, sum_qPow_coset, dvd_neg, Int.natCast_dvd_natCast]
  rcases hk.lt_or_eq with hlt | rfl
  · rw [if_neg hlt.ne]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · rw [if_neg fun hd => absurd (Nat.le_of_dvd hpos hd) (by omega),
        if_neg fun hd => absurd (Nat.le_of_dvd hpos hd) (by omega), sub_self]
  · simp [qBracket, mul_sub]

/-- The sum of `{k u} ∏ (C(u) - w t)` over `u = a + 2 i`. -/
lemma sum_qBracket_prod [r.AtLeastTwo] (a : ℂ) (w : ℕ → ℂ) : ∀ n k : ℕ, k + n ≤ r →
    ∑ i ∈ range r, qBracket r (k * (a + 2 * i)) *
        ∏ t ∈ range n, (qCosh r (a + 2 * i) - w t) =
      if k + n = r ∧ 0 < k then r * qBracket r (r * a) else 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [range_zero, prod_empty, mul_one, sum_qBracket_coset k (by omega) a]
    by_cases h : k = r
    · subst h; simp [NeZero.pos k]
    · simp [h]
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · simp
    have e : ∀ i : ℕ, qBracket r ((k + 1 : ℕ) * (a + 2 * i)) *
        ∏ t ∈ range (n + 1), (qCosh r (a + 2 * i) - w t) =
        qBracket r ((k + 1 + 1 : ℕ) * (a + 2 * i)) *
            ∏ t ∈ range n, (qCosh r (a + 2 * i) - w t) +
          qBracket r ((k : ℕ) * (a + 2 * i)) * ∏ t ∈ range n, (qCosh r (a + 2 * i) - w t) -
          w n * (qBracket r ((k + 1 : ℕ) * (a + 2 * i)) *
            ∏ t ∈ range n, (qCosh r (a + 2 * i) - w t)) := fun i => by
      rw [prod_range_succ, ← add_mul]
      have h := qBracket_mul_qCosh r ((k + 1 : ℕ) : ℂ) (a + 2 * i)
      push_cast at h ⊢
      rw [show (k : ℂ) + 1 - 1 = k by ring] at h
      linear_combination (∏ t ∈ range n, (qCosh r (a + 2 * i) - w t)) * h
    simp only [e, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum,
        ih _ (by omega : k + 1 + 1 + n ≤ r),
      ih _ (by omega : k + n ≤ r), ih _ (by omega : k + 1 + n ≤ r),
      if_neg (show ¬(k + n = r ∧ 0 < k) by omega),
      if_neg (show ¬(k + 1 + n = r ∧ 0 < k + 1) by omega), mul_zero, sub_zero, add_zero]
    exact if_congr (by omega) rfl rfl

/-- The sum over a period of a periodic function does not see a shift. -/
lemma sum_range_shift {f : ℤ → ℂ} (hf : ∀ m, f (m + r) = f m) (s : ℤ) :
    ∑ j ∈ range r, f (j + s) = ∑ j ∈ range r, f j := by
  have step : ∀ s : ℤ, ∑ j ∈ range r, f (j + (s + 1)) = ∑ j ∈ range r, f (j + s) := fun s => by
    have h := (sum_range_succ (fun j : ℕ => f (j + s)) r).symm.trans
      (sum_range_succ' (fun j : ℕ => f (j + s)) r)
    rw [show f ((r : ℕ) + s) = f ((0 : ℕ) + s) by rw [Nat.cast_zero, zero_add, add_comm, hf],
      add_left_inj] at h
    rw [h]
    exact sum_congr rfl fun j _ => congrArg f (by push_cast; ring)
  induction s using Int.induction_on with
  | zero => simp
  | succ s ih => rw [step, ih]
  | pred s ih => rw [← ih, ← step, sub_add_cancel]

/-- The sum over a period of a periodic function does not see a reflection. -/
lemma sum_range_sub {f : ℤ → ℂ} (hf : ∀ m, f (m + r) = f m) (s : ℤ) :
    ∑ j ∈ range r, f (s - j) = ∑ j ∈ range r, f j := by
  rw [← sum_range_reflect (fun j : ℕ => f (s - j))]
  refine Eq.trans (sum_congr rfl fun j hj => congrArg f ?_) (sum_range_shift hf (s - (r - 1 : ℕ)))
  have := mem_range.1 hj
  omega

/-- The summand: `{β} q^(A (β - 2 j))` times the brackets of `j + t` and `β - j - t`. -/
def bracketTerm (r : ℕ) (A : ℤ) (n : ℕ) (β : ℂ) (j : ℕ) : ℂ :=
  qBracket r β * qPow r (A * (β - 2 * j)) *
    ∏ t ∈ range n, (qBracket r ((j : ℂ) + (t + 1 : ℕ)) * qBracket r (β - j - (t + 1 : ℕ)))

lemma bracketTerm_eq (A : ℤ) (n : ℕ) (β : ℂ) (j : ℕ) :
    bracketTerm r A n β j = qBracket r β * qPow r (A * (β - 2 * j)) *
      ∏ t ∈ range n, (qCosh r β - qCosh r (β - 2 * j - 2 * (t + 1 : ℕ))) := by
  refine congrArg _ (prod_congr rfl fun t _ => ?_)
  rw [qBracket_mul_qBracket]
  ring_nf

/-- The sum of the summands over both periods. -/
lemma sum_bracketTerm [r.AtLeastTwo] (A : ℤ) {n : ℕ} (hn : n < r) (a : ℂ) :
    ∑ i ∈ range r, ∑ j ∈ range r, bracketTerm r A n (a + 2 * i) j =
      if n + 1 = r ∧ (r : ℤ) ∣ A then (r : ℂ) ^ 2 * qBracket r (r * a) * qPow r (A * a) else 0 := by
  set f : ℕ → ℤ → ℂ := fun i m => qBracket r (a + 2 * i) * qPow r (A * (a + 2 * m)) *
    ∏ t ∈ range n, (qCosh r (a + 2 * i) - qCosh r (a + 2 * m - 2 * (t + 1 : ℕ))) with hfdef
  have hf : ∀ i m, f i (m + r) = f i m := fun i m => by
    refine congrArg₂ (· * ·) (congrArg _ ?_) (prod_congr rfl fun t _ => congrArg _ ?_)
    · rw [show (A : ℂ) * (a + 2 * ((m + r : ℤ) : ℂ)) = A * (a + 2 * m) + 2 * r * A by
        push_cast; ring, qPow_add_two_mul]
    · rw [show a + 2 * ((m + r : ℤ) : ℂ) - 2 * ((t + 1 : ℕ) : ℂ) =
        a + 2 * m - 2 * ((t + 1 : ℕ) : ℂ) + r + r by push_cast; ring, qCosh_add_self,
        qCosh_add_self, neg_neg]
  have e : ∀ i, ∑ j ∈ range r, bracketTerm r A n (a + 2 * (i : ℕ)) j = ∑ k ∈ range r, f i k :=
    fun i => by
      rw [← sum_range_sub (hf i) i]
      refine sum_congr rfl fun j _ => ?_
      rw [bracketTerm_eq, hfdef]
      push_cast; ring_nf
  simp only [e]
  rw [sum_comm]
  have e2 : ∀ k : ℕ, ∑ i ∈ range r, f i k = qPow r (A * (a + 2 * k)) *
      if n + 1 = r then r * qBracket r (r * a) else 0 := fun k => by
    have h := sum_qBracket_prod (r := r) a (fun t => qCosh r (a + 2 * k - 2 * (t + 1 : ℕ))) n 1
        (by omega)
    simp only [Nat.cast_one, one_mul, zero_lt_one, and_true, add_comm 1 n] at h
    rw [← h, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hfdef, Int.cast_natCast]
    ring
  simp only [e2, ← Finset.sum_mul, sum_qPow_coset]
  by_cases h1 : n + 1 = r <;> by_cases h2 : (r : ℤ) ∣ A <;> simp [h1, h2]
  ring

/-- A function with period half of an even number, summed over the whole. -/
lemma sum_range_double {m : ℕ} {f : ℕ → ℂ} (hf : ∀ i, f (m + i) = f i) :
    ∑ i ∈ range (m + m), f i = 2 * ∑ i ∈ range m, f i := by
  rw [sum_range_add, two_mul]
  simp only [hf]

/-- The number of classes `a + 2 i` modulo `2 r'`: `r' = r` for odd and `r / 2` for even `r`. -/
def halfOrder (r : ℕ) : ℕ := if Even r then r / 2 else r

/-- Over `i < r'` the summands give the share `r' / r` of the whole. -/
lemma sum_bracketTerm_halfOrder [r.AtLeastTwo] (m : ℤ) {n : ℕ} (hn : n < r) (a : ℂ) :
    ∑ i ∈ range (halfOrder r), ∑ j ∈ range r,
        bracketTerm r (2 * m + n + 1 - r) n (a + 2 * i) j =
      (halfOrder r : ℂ) / r *
        if n + 1 = r ∧ (r : ℤ) ∣ 2 * m + n + 1 - r then
          (r : ℂ) ^ 2 * qBracket r (r * a) * qPow r (((2 * m + n + 1 - r : ℤ) : ℂ) * a) else 0 := by
  set A : ℤ := 2 * m + n + 1 - r with hA
  rw [← sum_bracketTerm A hn a, halfOrder]
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  split_ifs with he
  · obtain ⟨h, rfl⟩ := he
    rw [show (h + h) / 2 = h by omega]
    have per : ∀ i : ℕ, ∑ j ∈ range (h + h), bracketTerm (h + h) A n (a + 2 * (h + i : ℕ)) j =
        ∑ j ∈ range (h + h), bracketTerm (h + h) A n (a + 2 * i) j := fun i =>
      sum_congr rfl fun j _ => by
        rw [bracketTerm_eq, bracketTerm_eq, show a + 2 * ((h + i : ℕ) : ℂ) =
          a + 2 * i + ((h + h : ℕ) : ℂ) by push_cast; ring, qBracket_add_self, qCosh_add_self]
        have hp : qPow (h + h) (A * (a + 2 * (i : ℂ) + ((h + h : ℕ) : ℂ) - 2 * j)) =
            (-1) ^ A * qPow (h + h) (A * (a + 2 * (i : ℂ) - 2 * j)) := by
          rw [show (A : ℂ) * (a + 2 * (i : ℂ) + ((h + h : ℕ) : ℂ) - 2 * j) =
            A * ((h + h : ℕ) : ℂ) + A * (a + 2 * (i : ℂ) - 2 * j) by ring, qPow_add, qPow_int_mul,
            qPow_self]
        have hc : ∀ t : ℕ, qCosh (h + h)
            (a + 2 * (i : ℂ) + ((h + h : ℕ) : ℂ) - 2 * j - 2 * ((t + 1 : ℕ) : ℂ)) =
            -qCosh (h + h) (a + 2 * (i : ℂ) - 2 * j - 2 * ((t + 1 : ℕ) : ℂ)) := fun t => by
          rw [← qCosh_add_self]; ring_nf
        simp only [hp, hc, ← neg_sub', Finset.prod_neg, card_range]
        have hs : ((-1 : ℂ) ^ A) * (-1) ^ n = -1 := by
          rw [← zpow_natCast, ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
          exact Odd.neg_one_zpow ⟨m + n - h, by rw [hA]; push_cast; ring⟩
        linear_combination -(qBracket (h + h) (a + 2 * i) *
          qPow (h + h) (A * (a + 2 * (i : ℂ) - 2 * j)) *
          ∏ t ∈ range n, (qCosh (h + h) (a + 2 * i) -
            qCosh (h + h) (a + 2 * (i : ℂ) - 2 * j - 2 * ((t + 1 : ℕ) : ℂ)))) * hs
    rw [sum_range_double per]
    have hh : (h : ℂ) ≠ 0 := by
      intro h0; apply hr; push_cast; rw [h0]; ring
    push_cast
    field_simp
    ring
  · rw [div_self hr, one_mul]

end Canon
