/-
Tests for the correction terms of lens spaces.
-/
import Canon.Published2.LensSpaceCorrection.Recursion
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the correction terms of lens spaces

The recursion holds for all labels below `p + q`, as Ozsváth and Szabó state it, and the numbers
depend only on `q` modulo `p`. They are symmetric under conjugation.
-/

namespace Published2.LensSpaceCorrection.Sanity

/-- The number depends on the label modulo `p` only. -/
theorem lensCorrection_congr {p q : ℕ} {i j : ℤ} (h : i % p = j % p) :
    lensCorrection p q i = lensCorrection p q j := by
  rw [lensCorrection, h, lensCorrection.eq_1 p q j]

/-- The rule that the recursion gives for adding `q` to the label. -/
theorem lensCorrection_add_right {p q : ℕ} (h : p.Coprime q) (hp : 0 < p)
    (hrec : ∀ i : ℤ, 0 ≤ i → i < p + q → 0 < q → lensCorrection p q i =
      (p * q - (2 * i + 1 - p - q) ^ 2) / (4 * p * q) - lensCorrection q (p % q) i)
    {i : ℤ} (hi : 0 ≤ i) (hi' : i < p) :
    lensCorrection p q (i + q) = lensCorrection p q i - (2 * i + 1 - p) / p := by
  rcases q.eq_zero_or_pos with rfl | hq
  · obtain rfl : p = 1 := by simpa using h
    obtain rfl : i = 0 := by norm_num at hi'; omega
    simp
  · have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [hrec (i + q) (by omega) (by omega) hq, hrec i hi (by omega) hq,
      lensCorrection_congr (p := q) (i := i + q) (j := i) (by simp)]
    push_cast
    field_simp
    ring

/-- Property. The recursion holds for all labels below `p + q`, for coprime `p` and `q`. -/
theorem lensCorrection_eq {p q : ℕ} (h : p.Coprime q) (hp : 0 < p) (hq : 0 < q) {i : ℤ}
    (hi : 0 ≤ i) (hi' : i < p + q) : lensCorrection p q i =
      (p * q - (2 * i + 1 - p - q) ^ 2) / (4 * p * q) - lensCorrection q (p % q) i := by
  induction q using Nat.strong_induction_on generalizing p i with
  | _ q ih =>
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      rcases lt_or_ge n p with hn | hn
      · rw [lensCorrection, if_pos hq, Int.emod_eq_of_lt hi (by exact_mod_cast hn)]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        have hc : q.Coprime (p % q) := by
          rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact h
        have hm := ihn m (by omega) (by omega) (by push_cast at hi' ⊢; omega)
        have hr := lensCorrection_add_right (i := m) hc hq
          (fun j hj hj' hr => ih _ (Nat.mod_lt p hq) hc hq hr hj hj')
          (by omega) (by push_cast at hi'; omega)
        have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
        have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
        rw [lensCorrection_congr (p := p) (i := (m + p : ℕ)) (j := m) (by simp), hm,
          lensCorrection_congr (p := q) (i := (m + p : ℕ)) (j := m + (p % q : ℕ)) (by simp), hr]
        push_cast
        field_simp
        ring

/-- Property. The number depends on `q` modulo `p` only, as the lens space does. -/
theorem lensCorrection_mod {p q : ℕ} (h : p.Coprime q) (hp : 0 < p) (i : ℤ) :
    lensCorrection p (q % p) i = lensCorrection p q i := by
  rcases lt_or_ge q p with hq | hq
  · rw [Nat.mod_eq_of_lt hq]
  · have hi := Int.emod_nonneg i (Int.natCast_ne_zero.2 hp.ne')
    have hi' := Int.emod_lt_of_pos i (Int.natCast_pos.2 hp)
    rw [lensCorrection_congr (p := p) (q := q) (Int.emod_emod i p).symm,
      lensCorrection_congr (p := p) (q := q % p) (Int.emod_emod i p).symm,
      lensCorrection_eq h hp (hp.trans_le hq) hi (by omega)]
    rcases hq.eq_or_lt with rfl | hq
    · obtain rfl : p = 1 := by simpa using h
      simp [lensCorrection]
    · rw [Nat.mod_eq_of_lt hq, lensCorrection_eq h.symm (hp.trans hq) hp hi (by omega)]
      ring

/-- Property. Conjugation of `Spin^c` structures, which sends `i` to `q - 1 - i`, keeps the
number. -/
theorem lensCorrection_conj {p q : ℕ} (h : p.Coprime q) (hp : 0 < p) (i : ℤ) :
    lensCorrection p q (q - 1 - i) = lensCorrection p q i := by
  induction q using Nat.strong_induction_on generalizing p i with
  | _ q ih =>
    rcases q.eq_zero_or_pos with rfl | hq
    · simp [lensCorrection]
    · have hc : q.Coprime (p % q) := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact h
      have hi := Int.emod_nonneg i (Int.natCast_ne_zero.2 hp.ne')
      have hi' := Int.emod_lt_of_pos i (Int.natCast_pos.2 hp)
      rw [lensCorrection_congr (p := p) (i := q - 1 - i) (j := p + q - 1 - i % p)
          (Int.emod_emod_of_dvd _ (dvd_refl _) ▸ by
            simp [Int.sub_emod, add_sub_assoc]),
        lensCorrection_congr (p := p) (i := i) (j := i % p) (by simp),
        lensCorrection_eq h hp hq (by omega) (by omega), lensCorrection_eq h hp hq hi (by omega),
        ← ih _ (Nat.mod_lt p hq) hc hq (i % p),
        lensCorrection_congr (p := q) (i := p + q - 1 - i % p) (j := (p % q : ℕ) - 1 - i % p)
          (by simp [Int.sub_emod])]
      push_cast
      ring

/-- Value. The 3-sphere. -/
theorem lensCorrection_one_one (i : ℤ) : lensCorrection 1 1 i = 0 := by
  simp [lensCorrection]

/-- Value. The number of `-L(p, 1)`. -/
theorem lensCorrection_one_right (p : ℕ) (i : ℤ) :
    lensCorrection p 1 i = (p - (2 * (i % p : ℤ) - p) ^ 2) / (4 * p) := by
  rw [lensCorrection, if_pos one_pos, Nat.mod_one, lensCorrection, if_neg (lt_irrefl 0)]
  push_cast
  ring

/-- Value. The number of `-L(3, 2)` for its three labels. -/
theorem lensCorrection_three_two :
    (lensCorrection 3 2 0, lensCorrection 3 2 1, lensCorrection 3 2 2) = (-1 / 6, -1 / 6, 1 / 2) := by
  simp only [lensCorrection.eq_1 3 2, show 3 % 2 = 1 from rfl, lensCorrection_one_right]
  norm_num

/-- Value. The recursion gives the closed formula for the surgery on the unknot. -/
theorem unknotCorrection_eq_neg (p : ℕ) (i : ℤ) :
    unknotCorrection p i = -lensCorrection p 1 i := by
  rw [lensCorrection_one_right, unknotCorrection]
  ring

/-- Value. The real projective space. -/
theorem unknotCorrection_two :
    unknotCorrection 2 0 = 1 / 4 ∧ unknotCorrection 2 1 = -1 / 4 := by
  norm_num [unknotCorrection]

/-- Example. The space `-L(p, 1)` bounds the disc bundle of Euler number `-p` over the 2-sphere, and
the number is the greatest `(c² + 1) / 4` over the characteristic covectors `c` of its intersection
form with the given label. -/
theorem isGreatest_one {p : ℕ} (hp : 0 < p) (i : ℤ) :
    IsGreatest {x : ℚ | ∃ c : ℤ, c ≡ 2 * i - p [ZMOD 2 * p] ∧ x = (-(c ^ 2 / p) + 1) / 4}
      (lensCorrection p 1 i) := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hi := Int.emod_nonneg i (Int.natCast_ne_zero.2 hp.ne')
  have hi' := Int.emod_lt_of_pos i (Int.natCast_pos.2 hp)
  have hd := Int.emod_add_mul_ediv i p
  rw [lensCorrection_one_right]
  refine ⟨⟨2 * (i % p) - p, (Int.modEq_iff_dvd.2 ⟨i / p, by linear_combination -2 * hd⟩), ?_⟩, ?_⟩
  · push_cast
    field_simp
    ring
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hc
    obtain ⟨l, rfl⟩ : ∃ l : ℤ, c = 2 * (i % p) - p + 2 * p * l :=
      ⟨i / p - k, by linear_combination -hk - 2 * hd⟩
    have key : (2 * (i % p) - p) ^ 2 ≤ (2 * (i % p) - p + 2 * p * l) ^ 2 := by
      have hp0 := Int.natCast_nonneg p
      rcases lt_or_ge l 1 with hl | hl
      · have h1 : 0 ≤ l * (l + 1) := by
          rcases (show l ≤ 0 by omega).eq_or_lt with rfl | hl
          · simp
          · exact mul_nonneg_of_nonpos_of_nonpos hl.le (by omega)
        have := mul_nonneg (mul_nonneg hp0 (by omega : 0 ≤ -l)) (sub_nonneg.2 hi'.le)
        have := mul_nonneg (mul_nonneg hp0 hp0) h1
        linarith
      · have h1 : 0 ≤ p * (l - 1) := mul_nonneg hp0 (by omega)
        have := mul_nonneg (mul_nonneg hp0 (by omega : 0 ≤ l)) (add_nonneg hi (add_nonneg hi h1))
        linarith
    have key' : ((2 * (i % p : ℤ) - p) ^ 2 : ℚ) ≤ (2 * (i % p : ℤ) - p + 2 * p * l) ^ 2 := by
      exact_mod_cast key
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    field_simp
    linarith

/-- Example. The space `-L(3, 2)` bounds the plumbing of two spheres of square `-2`, and the number
is the greatest `(c² + 2) / 4` over the characteristic covectors `c = (2 a, 2 b)` with the given
label. -/
theorem isGreatest_three_two (i : ℤ) :
    IsGreatest {x : ℚ | ∃ a b : ℤ, a - b ≡ i + 1 [ZMOD 3] ∧
      x = (-(2 / 3 * ((2 * a) ^ 2 + (2 * a) * (2 * b) + (2 * b) ^ 2)) + 2) / 4}
      (lensCorrection 3 2 i) := by
  have hv : lensCorrection 3 2 i = if i % 3 = 2 then 1 / 2 else -1 / 6 := by
    have h := lensCorrection_three_two
    simp only [Prod.mk.injEq] at h
    have hi := Int.emod_nonneg i (b := 3) (by norm_num)
    have hi' := Int.emod_lt_of_pos i (b := 3) (by norm_num)
    rw [lensCorrection_congr (p := 3) (i := i) (j := i % 3) (by simp)]
    interval_cases i % 3 <;> simp [h]
  have e : ∀ a b : ℤ, (-(2 / 3 * ((2 * a : ℚ) ^ 2 + (2 * a) * (2 * b) + (2 * b) ^ 2)) + 2) / 4 =
      1 / 2 - 2 / 3 * ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℚ) := fun a b => by push_cast; ring
  rw [hv]
  refine ⟨?_, ?_⟩
  · split_ifs with h
    · exact ⟨0, 0, by simp [Int.ModEq]; omega, by norm_num⟩
    · rcases (by omega : i % 3 = 0 ∨ i % 3 = 1) with h | h
      · exact ⟨1, 0, by simp [Int.ModEq]; omega, by norm_num⟩
      · exact ⟨0, 1, by simp [Int.ModEq]; omega, by norm_num⟩
  · rintro _ ⟨a, b, hab, rfl⟩
    rw [e]
    have h0 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
    split_ifs with h
    · have : (0 : ℚ) ≤ (a ^ 2 + a * b + b ^ 2 : ℤ) := by exact_mod_cast h0
      linarith
    · have h1 : a ^ 2 + a * b + b ^ 2 ≠ 0 := fun h1 => by
        have ha : a = 0 := by nlinarith [sq_nonneg (a + 2 * b), sq_nonneg a]
        have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
        subst ha hb
        simp [Int.ModEq] at hab
        omega
      have : (1 : ℚ) ≤ (a ^ 2 + a * b + b ^ 2 : ℤ) := by 
        exact_mod_cast lt_of_le_of_ne h0 h1.symm
      linarith

end Published2.LensSpaceCorrection.Sanity
