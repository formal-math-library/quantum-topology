import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic


namespace QuantumGroup


theorem isAdmissibleSpinTriple_iff_printed (b₀ b₁ b₂ : ℚ) :
    IsAdmissibleSpinTriple b₀ b₁ b₂ ↔
      ((∃ n : ℕ, 2 * b₀ = n) ∧ (∃ n : ℕ, 2 * b₁ = n) ∧ (∃ n : ℕ, 2 * b₂ = n)) ∧
        (|b₀ + b₁| ≥ b₂ ∧ |b₀ + b₂| ≥ b₁ ∧ |b₁ + b₂| ≥ b₀) ∧ ∃ n : ℕ, b₀ + b₁ + b₂ = n := by
  constructor
  · rintro ⟨⟨n₀, n₁, n₂, h₀, h₁, h₂⟩, h01, h02, h12, hs⟩
    have p₀ : 0 ≤ b₀ := by have : (0 : ℚ) ≤ n₀ := Nat.cast_nonneg _; linarith
    have p₁ : 0 ≤ b₁ := by have : (0 : ℚ) ≤ n₁ := Nat.cast_nonneg _; linarith
    have p₂ : 0 ≤ b₂ := by have : (0 : ℚ) ≤ n₂ := Nat.cast_nonneg _; linarith
    rw [abs_of_nonneg (add_nonneg p₀ p₁), abs_of_nonneg (add_nonneg p₀ p₂),
      abs_of_nonneg (add_nonneg p₁ p₂)]
    exact ⟨⟨⟨n₀, h₀⟩, ⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩, ⟨h01, h02, h12⟩, hs⟩
  · rintro ⟨⟨⟨n₀, h₀⟩, ⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩, ⟨h01, h02, h12⟩, hs⟩
    have p₀ : 0 ≤ b₀ := by have : (0 : ℚ) ≤ n₀ := Nat.cast_nonneg _; linarith
    have p₁ : 0 ≤ b₁ := by have : (0 : ℚ) ≤ n₁ := Nat.cast_nonneg _; linarith
    have p₂ : 0 ≤ b₂ := by have : (0 : ℚ) ≤ n₂ := Nat.cast_nonneg _; linarith
    rw [abs_of_nonneg (add_nonneg p₀ p₁), abs_of_nonneg (add_nonneg p₀ p₂),
      abs_of_nonneg (add_nonneg p₁ p₂)] at *
    exact ⟨⟨n₀, n₁, n₂, h₀, h₁, h₂⟩, h01, h02, h12, hs⟩

theorem isAdmissibleSpinTriple_iff_printed_of_half_nat (b₀ b₁ b₂ : ℚ)
    (h : (∃ n : ℕ, 2 * b₀ = n) ∧ (∃ n : ℕ, 2 * b₁ = n) ∧ (∃ n : ℕ, 2 * b₂ = n)) :
    IsAdmissibleSpinTriple b₀ b₁ b₂ ↔
      |b₀ + b₁| ≥ b₂ ∧ |b₀ + b₂| ≥ b₁ ∧ |b₁ + b₂| ≥ b₀ ∧ ∃ n : ℕ, b₀ + b₁ + b₂ = n := by
  rw [isAdmissibleSpinTriple_iff_printed]
  constructor
  · rintro ⟨-, ⟨h1, h2, h3⟩, hs⟩
    exact ⟨h1, h2, h3, hs⟩
  · rintro ⟨h1, h2, h3, hs⟩
    exact ⟨h, ⟨h1, h2, h3⟩, hs⟩


theorem IsTuraevViroRoot.pow_two_mul_eq_one {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q) :
    q ^ (2 * r) = 1 := by
  rw [pow_mul]
  exact IsPrimitiveRoot.pow_eq_one h

theorem IsTuraevViroRoot.coe_pow_two_mul_eq_one {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q) :
    (q : ℂ) ^ (2 * r) = 1 := by
  rw [← Units.val_pow_eq_pow_val, h.pow_two_mul_eq_one, Units.val_one]

theorem isTuraevViroRoot_iff_isPrimitiveRoot_coe (r : ℕ) (q : ℂˣ) :
    IsTuraevViroRoot r q ↔ IsPrimitiveRoot ((q : ℂ) ^ 2) r := by
  rw [IsTuraevViroRoot, ← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val]

theorem isTuraevViroRoot_iff_printed (r : ℕ) (q : ℂˣ) :
    IsTuraevViroRoot r q ↔ (q : ℂ) ^ (2 * r) = 1 ∧ IsPrimitiveRoot ((q : ℂ) ^ 2) r := by
  rw [isTuraevViroRoot_iff_isPrimitiveRoot_coe]
  constructor
  · intro h
    refine ⟨?_, h⟩
    rw [pow_mul]
    exact h.pow_eq_one
  · exact fun h => h.2

theorem exists_isTuraevViroRoot_iff_printed {r : ℕ} (hr : r ≠ 0) (z : ℂ) :
    (∃ q : ℂˣ, (q : ℂ) = z ∧ IsTuraevViroRoot r q) ↔
      z ^ (2 * r) = 1 ∧ IsPrimitiveRoot (z ^ 2) r := by
  constructor
  · rintro ⟨q, rfl, h⟩
    exact (isTuraevViroRoot_iff_printed r q).1 h
  · rintro ⟨h1, h2⟩
    have hz : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at h1
      exact zero_ne_one h1
    refine ⟨Units.mk0 z hz, rfl, ?_⟩
    rw [isTuraevViroRoot_iff_isPrimitiveRoot_coe, Units.val_mk0]
    exact h2


theorem thetaSymbol_sign_zpow_neg (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

theorem thetaSymbol_sign_zpow_neg_natCast (n : ℕ) : (-1 : ℂ) ^ (-(n : ℤ)) = (-1 : ℂ) ^ n := by
  rw [thetaSymbol_sign_zpow_neg, zpow_natCast]

theorem sub_inv_mul_balancedInt_natCast (q : ℂˣ) (n : ℕ) :
    ((q : ℂ) - (q : ℂ)⁻¹) * balancedInt q n = (q : ℂ) ^ n - (q : ℂ)⁻¹ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [balancedInt]
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have hs : (n : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hn)
  simp only [balancedInt, hs, Int.natAbs_natCast, Int.cast_one, one_mul, Finset.mul_sum,
    Units.val_zpow_eq_zpow_val]
  have key : ∀ k ∈ Finset.range n, ((q : ℂ) - (q : ℂ)⁻¹) * (q : ℂ) ^ ((n : ℤ) - 1 - 2 * k) =
      (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℕ)) - (q : ℂ) ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
    intro k _
    have h1 := zpow_add_one₀ hx ((n : ℤ) - 1 - 2 * k)
    have h2 := zpow_sub_one₀ hx ((n : ℤ) - 1 - 2 * k)
    have e1 : (n : ℤ) - 1 - 2 * k + 1 = n - 2 * k := by ring
    have e2 : (n : ℤ) - 1 - 2 * k - 1 = n - 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
    ring
  rw [Finset.sum_congr rfl key,
    Finset.sum_range_sub' (fun i : ℕ => (q : ℂ) ^ ((n : ℤ) - 2 * (i : ℤ)))]
  have e3 : (n : ℤ) - 2 * (n : ℤ) = -(n : ℤ) := by ring
  simp only [Nat.cast_zero, mul_zero, sub_zero, e3, zpow_neg, zpow_natCast, inv_pow]

theorem IsTuraevViroRoot.balancedInt_ne_zero {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q)
    {n : ℕ} (hn : 0 < n) (hnr : n < r) : balancedInt q (n : ℤ) ≠ 0 := by
  intro h0
  have hp : IsPrimitiveRoot ((q : ℂ) ^ 2) r := (isTuraevViroRoot_iff_isPrimitiveRoot_coe r q).1 h
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have key := sub_inv_mul_balancedInt_natCast q n
  rw [h0, mul_zero, inv_pow] at key
  have hqn : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ hx
  have h2n : ((q : ℂ) ^ 2) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have : (q : ℂ) ^ n = ((q : ℂ) ^ n)⁻¹ := by linear_combination -key
    have h1 : (q : ℂ) ^ n * (q : ℂ) ^ n = 1 := by
      calc (q : ℂ) ^ n * (q : ℂ) ^ n = (q : ℂ) ^ n * ((q : ℂ) ^ n)⁻¹ := by rw [← this]
        _ = 1 := mul_inv_cancel₀ hqn
    rw [sq]
    exact h1
  have hdvd := hp.dvd_of_pow_eq_one n h2n
  exact absurd (Nat.le_of_dvd hn hdvd) (by omega)

theorem IsTuraevViroRoot.balancedFactorial_ne_zero {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q)
    {n : ℕ} (hnr : n < r) : balancedFactorial q n ≠ 0 := by
  rw [balancedFactorial, Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.mem_range] at hk
  have := h.balancedInt_ne_zero (n := k + 1) (by omega) (by omega)
  push_cast at this
  exact this

theorem thetaSymbol_denominator_ne_zero {r i j k : ℕ} {q : ℂˣ}
    (hijk : IsAdmissibleColorTriple r i j k) (hq : IsTuraevViroRoot r q) :
    balancedFactorial q ((i + j + k) / 2 + 1) ≠ 0 := by
  obtain ⟨hi, -, -, -, -, -, -, hle⟩ := hijk
  simp only [levelColors, Finset.mem_range] at hi
  exact hq.balancedFactorial_ne_zero (by omega)

theorem thetaSymbol_eq_printed (q : ℂˣ) {i j k a b c s : ℕ}
    (ha : 2 * (a : ℤ) = i + j - k) (hb : 2 * (b : ℤ) = j + k - i)
    (hc : 2 * (c : ℤ) = k + i - j) (hs : 2 * (s : ℤ) = i + j + k) :
    thetaSymbol q i j k = (-1 : ℂ) ^ (-(s : ℤ)) *
      (balancedFactorial q a * balancedFactorial q b * balancedFactorial q c) /
        balancedFactorial q (s + 1) := by
  have e1 : (i + j + k) / 2 = s := by omega
  have e2 : (i + j - k) / 2 = a := by omega
  have e3 : (j + k - i) / 2 = b := by omega
  have e4 : (k + i - j) / 2 = c := by omega
  rw [thetaSymbol, e1, e2, e3, e4, thetaSymbol_sign_zpow_neg_natCast]

theorem thetaSymbol_eq_printed_of_admissible {r i j k : ℕ} (q : ℂˣ)
    (hijk : IsAdmissibleColorTriple r i j k) :
    ∃ a b c s : ℕ, 2 * (a : ℤ) = i + j - k ∧ 2 * (b : ℤ) = j + k - i ∧
      2 * (c : ℤ) = k + i - j ∧ 2 * (s : ℤ) = i + j + k ∧
      thetaSymbol q i j k = (-1 : ℂ) ^ (-(s : ℤ)) *
        (balancedFactorial q a * balancedFactorial q b * balancedFactorial q c) /
          balancedFactorial q (s + 1) ∧
      (IsTuraevViroRoot r q → balancedFactorial q (s + 1) ≠ 0) := by
  obtain ⟨-, -, -, h1, h2, h3, ⟨m, hm⟩, -⟩ := id hijk
  have ha : 2 * (((i + j - k) / 2 : ℕ) : ℤ) = i + j - k := by omega
  have hb : 2 * (((j + k - i) / 2 : ℕ) : ℤ) = j + k - i := by omega
  have hc : 2 * (((k + i - j) / 2 : ℕ) : ℤ) = k + i - j := by omega
  have hs : 2 * (((i + j + k) / 2 : ℕ) : ℤ) = i + j + k := by omega
  refine ⟨_, _, _, _, ha, hb, hc, hs, thetaSymbol_eq_printed q ha hb hc hs, fun hq => ?_⟩
  exact thetaSymbol_denominator_ne_zero hijk hq

theorem thetaSymbol_eq_zero_of_denominator_eq_zero {q : ℂˣ} {i j k : ℕ}
    (h : balancedFactorial q ((i + j + k) / 2 + 1) = 0) : thetaSymbol q i j k = 0 := by
  rw [thetaSymbol, h, div_zero]

theorem thetaSymbol_one_zero_zero (q : ℂˣ) : thetaSymbol q 1 0 0 = 1 := by
  simp [thetaSymbol, balancedFactorial, balancedInt]

theorem thetaSymbol_one_one_zero_of_isPrimitiveRoot_six {q : ℂˣ}
    (hq : IsPrimitiveRoot (q : ℂ) 6) : IsTuraevViroRoot 3 q ∧ thetaSymbol q 1 1 0 = -1 := by
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have h3 : ((q : ℂ) ^ 2) ^ 3 = 1 := by rw [← pow_mul]; exact hq.pow_eq_one
  refine ⟨(isTuraevViroRoot_iff_isPrimitiveRoot_coe 3 q).2 (hq.pow (by norm_num) rfl), ?_⟩
  have hcube : (q : ℂ) ^ 3 = -1 := by
    have hne : (q : ℂ) ^ 3 ≠ 1 := hq.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h6 : ((q : ℂ) ^ 3 - 1) * ((q : ℂ) ^ 3 + 1) = 0 := by
      have : (q : ℂ) ^ 6 = 1 := hq.pow_eq_one
      linear_combination this
    rcases mul_eq_zero.1 h6 with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linear_combination h
  have hne1 : (q : ℂ) + 1 ≠ 0 := by
    intro h
    have : (q : ℂ) = -1 := by linear_combination h
    have h2 : (q : ℂ) ^ 2 ≠ 1 := hq.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    exact h2 (by rw [this]; norm_num)
  have hquad : (q : ℂ) ^ 2 - q + 1 = 0 := by
    have : ((q : ℂ) + 1) * ((q : ℂ) ^ 2 - q + 1) = 0 := by linear_combination hcube
    exact (mul_eq_zero.1 this).resolve_left hne1
  have hsum : (q : ℂ) + (q : ℂ)⁻¹ = 1 := by
    field_simp
    linear_combination hquad
  have hval : thetaSymbol q 1 1 0 = -((q : ℂ) + (q : ℂ)⁻¹)⁻¹ := by
    simp [thetaSymbol, balancedFactorial, balancedInt, Finset.prod_range_succ,
      Finset.sum_range_succ]
    ring_nf
  rw [hval, hsum]
  norm_num

end QuantumGroup
