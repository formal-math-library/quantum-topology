import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Twist
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyGaussSum

/-!
# The twist element at a root of unity

For a primitive `4r`-th root of unity `z` with `r ≥ 2` and `v = z ^ 2`, Habiro's twist element,
cut after `⌊(r - 2) / 2⌋`, and the Kirby colour with a twist of the opposite sign, divided by its
value on the curled unknot, have the same pairing with every odd-dimensional representation. This
is the unknotted case of his Lemma 11.2.
-/

noncomputable section

open Finset

namespace Canon

variable {r : ℕ} {z : ℂˣ}

lemma primitiveRoot_sq (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (hr : r ≠ 0) :
    IsPrimitiveRoot ((z ^ 2 : ℂˣ) : ℂ) (2 * r) := by
  rw [Units.val_pow_eq_pow_val]
  exact hz.pow (by omega) (by ring)

lemma qBrace_eq_zero_of_dvd (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (hr : r ≠ 0) {i : ℤ}
    (h : (r : ℤ) ∣ i) : qBrace (z ^ 2) i = 0 := by
  obtain ⟨c, rfl⟩ := h
  have h2 := primitiveRoot_sq hz hr
  rw [qBrace, sub_eq_zero, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    ← sub_eq_zero, sub_eq_zero, ← div_eq_one_iff_eq (zpow_ne_zero _ (z ^ 2).ne_zero),
    ← zpow_sub₀ (z ^ 2).ne_zero, h2.zpow_eq_one_iff_dvd]
  exact ⟨c, by push_cast; ring⟩

lemma qBrace_one_ne_zero (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (hr : 2 ≤ r) :
    qBrace (z ^ 2) 1 ≠ 0 := by
  have h2 := primitiveRoot_sq hz (by omega)
  rw [qBrace, sub_ne_zero, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    ne_eq, ← div_eq_one_iff_eq (zpow_ne_zero _ (z ^ 2).ne_zero),
    ← zpow_sub₀ (z ^ 2).ne_zero, h2.zpow_eq_one_iff_dvd]
  intro h
  have := Int.le_of_dvd (by norm_num) h
  omega

/-- The terms with `2n + 1 ≥ r` vanish at a primitive `4r`-th root. -/
lemma twistTerm_eq_zero_of_le (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (hr : 2 ≤ r) {n : ℕ}
    (hn : r ≤ 2 * n + 1) (k : ℕ) : twistTerm (z ^ 2) n k = 0 := by
  rw [twistTerm]
  rcases hn.eq_or_lt with h | h
  · have h0 : qNat (z ^ 2) (2 * n + 1) = 0 := by
      have := (qBrace_natCast (z ^ 2) r).symm.trans
        (qBrace_eq_zero_of_dvd hz (by omega) dvd_rfl)
      refine (h ▸ this |> mul_eq_zero.1).resolve_left ?_
      simpa [qBrace] using qBrace_one_ne_zero hz hr
    rw [h0, mul_zero, zero_mul]
  · have hmod : 2 * n % r < r := Nat.mod_lt _ (by omega)
    obtain ⟨j, hj, hdvd⟩ : ∃ j < n, (r : ℤ) ∣ ((2 * n : ℕ) : ℤ) - j := by
      rcases lt_or_ge (2 * n % r) n with h' | h'
      · exact ⟨2 * n % r, h', ⟨(2 * n / r : ℕ), by
          rw [sub_eq_iff_eq_add]
          exact_mod_cast ((Nat.div_add_mod (2 * n) r).symm)⟩⟩
      · exact ⟨2 * n - r, by
          have : n < r := by omega
          omega, ⟨1, by omega⟩⟩
    rw [qBraceProd_eq_zero _ hj (qBrace_eq_zero_of_dvd hz (by omega) hdvd), mul_zero]

/-- `{i} {i m} z ^ (-i²)`, the summand of the twisted Kirby colour paired with the colour `m`. -/
def kirbyPairTerm (z : ℂˣ) (m : ℕ) (i : ℤ) : ℂ :=
  qBrace (z ^ 2) i * qBrace (z ^ 2) (i * m) * (z : ℂ) ^ (-i ^ 2)

lemma kirbyPairTerm_eq (m : ℕ) (i : ℤ) : kirbyPairTerm z m i =
    (z : ℂ) ^ ((m + 1 : ℤ) ^ 2) *
        ((z : ℂ) ^ (-(i - (m + 1)) ^ 2) + (z : ℂ) ^ (-(i + (m + 1)) ^ 2)) -
      (z : ℂ) ^ ((m - 1 : ℤ) ^ 2) *
        ((z : ℂ) ^ (-(i - (m - 1)) ^ 2) + (z : ℂ) ^ (-(i + (m - 1)) ^ 2)) := by
  have h0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hsq : ∀ j : ℤ, (((z ^ 2) ^ j : ℂˣ) : ℂ) = (z : ℂ) ^ (2 * j) := fun j => by
    rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, zpow_mul]
    norm_cast
  simp only [kirbyPairTerm, qBrace, hsq, sub_mul, mul_sub, mul_add, ← zpow_add₀ h0]
  ring_nf

lemma periodic_zpow_neg_sq (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) :
    Function.Periodic (fun i : ℤ => (z : ℂ) ^ (-i ^ 2)) ((2 * r : ℕ) : ℤ) := by
  intro i
  simp only
  rw [show -(i + ((2 * r : ℕ) : ℤ)) ^ 2 = -i ^ 2 + (4 * r : ℕ) * (-(i + r)) by push_cast; ring,
    zpow_add₀ z.ne_zero, zpow_mul, zpow_natCast, hz.pow_eq_one, one_zpow, mul_one]

/-- The summed `kirbyPairTerm` is a Gauss sum times `z ^ (m² + 1) {m}`. -/
theorem sum_kirbyPairTerm (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (hr : r ≠ 0) (m : ℕ) :
    ∑ i ∈ range r, kirbyPairTerm z m i =
      (∑ i ∈ range (2 * r), (z : ℂ) ^ (-(i : ℤ) ^ 2)) *
        ((z : ℂ) ^ ((m : ℤ) ^ 2 + 1) * qBrace (z ^ 2) m) := by
  have hper := periodic_zpow_neg_sq hz
  have hp : Function.Periodic (kirbyPairTerm z m) ((2 * r : ℕ) : ℤ) := by
    intro i
    have e : ∀ c : ℤ, (z : ℂ) ^ (-(i + ((2 * r : ℕ) : ℤ) + c) ^ 2) = (z : ℂ) ^ (-(i + c) ^ 2) :=
      fun c => by rw [show i + ((2 * r : ℕ) : ℤ) + c = i + c + (2 * r : ℕ) by ring]; exact hper _
    simp only [kirbyPairTerm_eq, sub_eq_add_neg (G := ℤ) (a := _ + _), sub_eq_add_neg (G := ℤ)
      (a := i), e]
  have heven : ∀ i : ℤ, kirbyPairTerm z m (-i) = kirbyPairTerm z m i := fun i => by
    simp only [kirbyPairTerm, qBrace, neg_mul, neg_neg, neg_sq]
    ring
  have hfull : ∑ i ∈ range (2 * r), kirbyPairTerm z m i =
      2 * ((∑ i ∈ range (2 * r), (z : ℂ) ^ (-(i : ℤ) ^ 2)) *
        ((z : ℂ) ^ ((m : ℤ) ^ 2 + 1) * qBrace (z ^ 2) m)) := by
    simp only [kirbyPairTerm_eq, sum_sub_distrib, ← mul_sum, sum_add_distrib,
      sub_eq_add_neg (G := ℤ) (a := Nat.cast _), sum_range_periodic_shift hper]
    rw [qBrace, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    simp only [mul_sub, ← zpow_add₀ z.ne_zero]
    push_cast
    ring_nf
  have h0 : kirbyPairTerm z m 0 = 0 := by simp [kirbyPairTerm]
  have hr0 : kirbyPairTerm z m r = 0 := by
    simp [kirbyPairTerm, qBrace_eq_zero_of_dvd hz hr dvd_rfl]
  have hhalf : ∑ i ∈ range (2 * r), kirbyPairTerm z m i =
      2 * ∑ i ∈ range r, kirbyPairTerm z m i := by
    rw [show 2 * r = r + r by ring, sum_range_add, two_mul]
    congr 1
    have e : ∀ i ∈ range r, kirbyPairTerm z m ((r + i : ℕ) : ℤ) =
        kirbyPairTerm z m (((r - 1 - i : ℕ) + 1 : ℕ) : ℤ) := fun i hi => by
      have := mem_range.1 hi
      rw [← heven, ← hp (-((r + i : ℕ) : ℤ))]
      congr 1
      omega
    rw [sum_congr rfl e, sum_range_reflect (fun j => kirbyPairTerm z m ((j + 1 : ℕ) : ℤ)) r]
    have h := (sum_range_succ' (fun j : ℕ => kirbyPairTerm z m j) r).symm.trans
      (sum_range_succ (fun j : ℕ => kirbyPairTerm z m j) r)
    rw [Nat.cast_zero, h0, hr0, add_zero, add_zero] at h
    exact h
  exact mul_left_cancel₀ two_ne_zero (hhalf.symm.trans hfull)

/-- The Kirby colour with a negative twist, paired with the colour `m`, is the positive twist
`z ^ (m² - 1)` times `[m]`, up to its value on the curled unknot (Habiro's (11.3)). -/
theorem sum_kirby_pair (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (hr : 2 ≤ r) (m : ℕ) :
    ∑ i ∈ range (r - 1), qNat (z ^ 2) (i + 1) * qNat (z ^ 2) ((i + 1) * m) *
        (z : ℂ) ^ (1 - ((i : ℤ) + 1) ^ 2) =
      (z : ℂ) ^ ((m : ℤ) ^ 2 - 1) * qNat (z ^ 2) m *
        ∑ i ∈ range (r - 1), qNat (z ^ 2) (i + 1) ^ 2 * (z : ℂ) ^ (1 - ((i : ℤ) + 1) ^ 2) := by
  have hb : ((z ^ 2 : ℂˣ) : ℂ) - (((z ^ 2)⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    simpa [qBrace] using qBrace_one_ne_zero hz hr
  obtain ⟨b, hbdef⟩ : ∃ b, ((z ^ 2 : ℂˣ) : ℂ) - (((z ^ 2)⁻¹ : ℂˣ) : ℂ) = b := ⟨_, rfl⟩
  rw [hbdef] at hb
  have hsum : ∀ c : ℕ, b ^ 2 * ∑ i ∈ range (r - 1), qNat (z ^ 2) (i + 1) *
      qNat (z ^ 2) ((i + 1) * c) * (z : ℂ) ^ (1 - ((i : ℤ) + 1) ^ 2) =
      (z : ℂ) * ∑ i ∈ range r, kirbyPairTerm z c i := by
    intro c
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel, sum_range_succ' _ s, mul_add, mul_sum, mul_sum,
      show kirbyPairTerm z c ((0 : ℕ) : ℤ) = 0 by simp [kirbyPairTerm], mul_zero, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [kirbyPairTerm, ← Nat.cast_mul, qBrace_natCast, qBrace_natCast, hbdef, sub_eq_add_neg,
      zpow_add₀ z.ne_zero, zpow_one, Nat.cast_succ]
    ring
  refine mul_left_cancel₀ (pow_ne_zero 2 hb) ?_
  have h1 := hsum 1
  simp only [mul_one, ← pow_two] at h1
  rw [hsum m, mul_left_comm (b ^ 2), h1, sum_kirbyPairTerm hz (by omega),
    sum_kirbyPairTerm hz (by omega), qBrace_natCast, qBrace_natCast, qNat_one, hbdef,
    show (m : ℤ) ^ 2 + 1 = ((m : ℤ) ^ 2 - 1) + (((1 : ℕ) : ℤ) ^ 2 + 1) by push_cast; ring,
    zpow_add₀ z.ne_zero]
  ring

end Canon
