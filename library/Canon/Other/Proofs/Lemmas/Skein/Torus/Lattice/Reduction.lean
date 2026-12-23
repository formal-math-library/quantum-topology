import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Descent
import Mathlib.Data.Int.DivMod
import Mathlib.Logic.Relation

/-!
# Reduction of lattice cycles on the torus with at most one hole

A free turn with no hole in its strip may be shortened by flips across single squares and then
pulled straight, which shortens the cycle by two.
When every free turn holds the hole, the turns in two opposite directions put edges on both sides
of it, so the cycle is a square. Thus every cycle reduces to a square or to a staircase.
-/

namespace Canon.Skein.Torus.Lattice

namespace Cycle

variable {N : ℤ × ℤ} {C : Cycle N} {e f : ℤ × ℤ} {j : ℤ} {L : ℕ}

/-- Along a turn the last step is `f`. -/
lemma IsTurn.point_last (h : C.IsTurn j e f L) :
    C.point (j + L + 1) = C.point (j + L + 2) - f := by
  rw [h.last, show j + (L : ℤ) + 1 = j + 1 + L by ring, h.base L le_rfl]
  abel

/-- A turn fits in one period. -/
lemma IsTurn.add_two_le (h : C.IsTurn j e f L) : L + 2 ≤ C.length := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ : ∃ m : ℕ, C.length = m + 1 := ⟨C.length - 1, by have := C.length_pos; omega⟩
  -- the first step repeats a period later, where it is a step of the base or the last one
  have hp : C.point (j + 1 + m + 1) - C.point (j + 1 + m) = -f := by
    have := C.step_add_mul j 1 1
    rw [h.point_succ, sub_sub_cancel_left, one_mul, hm] at this
    rw [← this]
    congr 2 <;> push_cast <;> ring
  rcases (show m < L ∨ m = L by omega) with hm' | rfl
  · rw [show j + 1 + (m : ℤ) + 1 = j + 1 + (m + 1 : ℕ) by push_cast; ring, h.base (m + 1) hm',
      h.base m hm'.le] at hp
    have he : e = -f := by
      rw [← hp]; push_cast; rw [add_smul, one_smul]; abel
    have := h.frame.2.2
    subst he
    rcases h.frame.2.1 with rfl | rfl | rfl | rfl <;> simp at this
  · rw [show j + 1 + (m : ℤ) + 1 = j + m + 2 by ring, show j + 1 + (m : ℤ) = j + m + 1 by ring,
      h.point_last, sub_sub_cancel] at hp
    exact h.frame.2.1.ne_neg hp

/-- A turn of one step in a cycle of four steps makes it a square. -/
lemma IsTurn.isSquare_of_point_pred (h : C.IsTurn j e f L) (hL : L = 1)
    (hp : C.point (j - 1) = C.point j + e) : C.IsSquare := by
  subst hL
  have h3 : C.point (j + 3) = C.point j + e := by
    simpa [add_assoc] using h.last
  obtain ⟨k, hk⟩ := C.injective (j + 3) (j - 1) (by rw [hp, h3])
  have hlen := h.add_two_le
  have hk1 : k = 1 := by
    have h4 : k * (C.length : ℤ) = 4 := by omega
    have hkpos : 0 < k := pos_of_mul_pos_left (by omega) (Int.natCast_nonneg C.length)
    rcases (show k = 1 ∨ 2 ≤ k by omega) with hk1 | hk2
    · exact hk1
    · exfalso
      have := mul_le_mul_of_nonneg_right hk2 (Int.natCast_nonneg C.length)
      omega
  subst hk1
  refine ⟨by omega, ?_⟩
  have := C.periodic (j - 1)
  rw [show j - 1 + (C.length : ℤ) = j + 3 by omega, h3, hp] at this
  exact (add_eq_left.1 this.symm)

/-- An edge on the closing row of a free turn makes the cycle a square. -/
lemma IsTurn.isSquare_of_side (hN : IsWide N) (h : C.IsTurn j e f L) (hfree : C.IsFree j e L)
    {k : ℕ} (hk : k < L) (hside : C.HasSide (C.stripCentre j e f k + f)) : C.IsSquare := by
  obtain ⟨i, hi⟩ := hside
  have hi' : Cong (N + N) (C.point i + C.point (i + 1))
      (C.point j + (k : ℤ) • e + (C.point j + (k : ℤ) • e) + e) := by
    convert hi using 1
    rw [stripCentre, add_smul, two_mul, add_smul, one_smul]
    abel
  have halve : ∀ p q : ℤ × ℤ, Cong (N + N) (p + p) (q + q) → Cong N p q := fun p q hpq => by
    constructor
    · refine (mul_dvd_mul_iff_left (two_ne_zero (α := ℤ))).1 ?_
      simpa [two_mul, add_sub_add_comm] using hpq.1
    · refine (mul_dvd_mul_iff_left (two_ne_zero (α := ℤ))).1 ?_
      simpa [two_mul, add_sub_add_comm] using hpq.2
  set P := C.point j + (k : ℤ) • e
  -- the two endpoints of the edge are the two corners on that row
  obtain ⟨a, b, ha, hb, σ, hσ, hab⟩ : ∃ a b, Cong N (C.point a) P ∧
      Cong N (C.point b) (P + e) ∧ ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ b = a + σ := by
    obtain ⟨d, hd, hd'⟩ : ∃ d, C.point (i + 1) = C.point i + d ∧ IsStep d :=
      ⟨_, by abel, C.step i⟩
    rw [hd] at hi'
    rcases h.frame.step_eq hd' with rfl | rfl | rfl | rfl
    · have hP : Cong N (C.point i) P := halve _ _ <| by
        convert hi'.sub (Cong.refl d) using 1 <;> abel
      exact ⟨i, i + 1, hP, by rw [hd]; exact hP.add (Cong.refl d), 1, .inl rfl, rfl⟩
    · have hP : Cong N (C.point i) (P + e) := halve _ _ <| by
        convert hi'.add (Cong.refl e) using 1 <;> abel
      refine ⟨i + 1, i, ?_, hP, -1, .inr rfl, by ring⟩
      rw [hd]
      simpa using hP.add (Cong.refl (-e))
    all_goals
      exfalso
      have h1 := hi'.1
      have h2 := hi'.2
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      rw [Prod.fst_add N N, show (N.1 + N.1) * u = 2 * (N.1 * u) by ring] at hu
      rw [Prod.snd_add N N, show (N.2 + N.2) * v = 2 * (N.2 * v) by ring] at hv
      generalize N.1 * u = A at hu
      generalize N.2 * v = B at hv
      obtain ⟨he, hf, h0⟩ := h.frame
      rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
        first
        | (simp at h0; done)
        | (simp at hu hv; omega)
  have hk0 : k = 0 := by
    by_contra hne
    exact hfree k (by omega) hk a ha
  subst hk0
  have hL : L = 1 := by
    by_contra hne
    refine hfree 1 one_pos (by omega) b ?_
    convert hb using 1
    simp [P]
  have haj : Cong N (C.point a) (C.point j) := by simpa [P] using ha
  have hbj : Cong N (C.point b) (C.point j + e) := by simpa [P] using hb
  exact h.isSquare_of_point_pred hL (h.left_corner hN hσ hbj hab.symm haj)

end Cycle

variable {N : ℤ × ℤ}

/-- A unit turn round a square without a hole gives a reduction, unless the cycle is a square. -/
theorem exists_reduces (H : Set (ℤ × ℤ)) {C : Cycle N} {j : ℤ} {e f : ℤ × ℤ}
    (hU : C.IsTurn j e f 1) (hhole : ¬Blocked N H (C.stripCentre j e f 0)) (hsq : ¬C.IsSquare) :
    ∃ C', Reduces H C C' := by
  obtain ⟨n, hn⟩ : ∃ n, C.length = n + 2 := ⟨C.length - 2, by have := hU.add_two_le; omega⟩
  have hn0 : 0 < n := by have := hU.add_two_le; omega
  have hlast : C.point (j + 3) = C.point j + e := by simpa [add_assoc] using hU.last
  -- one period of the new cycle, continued one step
  let q : ℤ → ℤ × ℤ := fun a => if a = 0 then C.point j else C.point (j + a + 2)
  have hqn : q n = q 0 + C.shift := by
    simp only [q, if_neg (show (n : ℤ) ≠ 0 by omega), if_pos rfl]
    rw [show j + (n : ℤ) + 2 = j + C.length by omega, C.periodic]
  let p : ℤ → ℤ × ℤ := fun a => q (a % n) + (a / n) • C.shift
  have hp : ∀ a k : ℤ, 0 ≤ a → a ≤ n → p (a + k * n) = q a + k • C.shift := fun a k ha₀ ha => by
    rcases ha.lt_or_eq with ha | rfl
    · simp only [p]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt ha₀ ha,
        Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt ha₀ ha, zero_add]
    · simp only [p]
      rw [Int.add_mul_emod_self_right, Int.emod_self, Int.add_mul_ediv_right _ _ (by omega),
        Int.ediv_self (by omega), hqn, add_smul, one_smul, add_assoc]
  have hsplit : ∀ i : ℤ, ∃ a k : ℤ, 0 ≤ a ∧ a < n ∧ i = a + k * n := fun i =>
    ⟨i % n, i / n, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      (Int.emod_add_ediv_mul i n).symm⟩
  have hqstep : ∀ a : ℤ, 0 ≤ a → a < n → IsStep (q (a + 1) - q a) := fun a ha₀ ha => by
    rcases eq_or_ne a 0 with rfl | h0
    · rw [show q (0 + 1) = C.point (j + 3) by simp [q, add_assoc],
        show q 0 = C.point j by simp [q], hlast, add_sub_cancel_left]
      exact hU.frame.1
    · simp only [q, if_neg h0, if_neg (show a + 1 ≠ 0 by omega)]
      have := C.step (j + a + 2)
      rwa [show j + a + 2 + 1 = j + (a + 1) + 2 by ring] at this
  have hqinj : ∀ a b : ℤ, 0 ≤ a → a < n → 0 ≤ b → b < n → Cong N (q a) (q b) → a = b := by
    intro a b ha₀ ha hb₀ hb h
    have key : ∀ c : ℤ, 0 ≤ c → c < n → ∃ c', q c = C.point (j + c') ∧
        ((c = 0 ∧ c' = 0) ∨ (0 < c ∧ c' = c + 2)) := fun c hc₀ hc => by
      rcases eq_or_ne c 0 with rfl | h0
      · exact ⟨0, by simp [q], .inl ⟨rfl, rfl⟩⟩
      · exact ⟨c + 2, by simp [q, h0, add_assoc], .inr ⟨by omega, rfl⟩⟩
    obtain ⟨a', hqa, ha'⟩ := key a ha₀ ha
    obtain ⟨b', hqb, hb'⟩ := key b hb₀ hb
    rw [hqa, hqb] at h
    obtain ⟨k, hk⟩ := C.injective _ _ h
    rcases (show k ≤ -1 ∨ k = 0 ∨ 1 ≤ k by omega) with hk' | hk' | hk'
    · have := mul_le_mul_of_nonneg_right hk' (Int.natCast_nonneg C.length); omega
    · subst hk'; omega
    · have := mul_le_mul_of_nonneg_right hk' (Int.natCast_nonneg C.length); omega
  have hinj : ∀ i i', Cong N (p i) (p i') → ∃ k : ℤ, i = i' + k * n := fun i i' h => by
    obtain ⟨a, k, ha₀, ha, rfl⟩ := hsplit i
    obtain ⟨b, l, hb₀, hb, rfl⟩ := hsplit i'
    rw [hp a k ha₀ ha.le, hp b l hb₀ hb.le] at h
    obtain rfl := hqinj a b ha₀ ha hb₀ hb
      (((C.cong_add_smul _ k).symm.trans h).trans (C.cong_add_smul _ l))
    exact ⟨k - l, by ring⟩
  have hper : ∀ i, p (i + n) = p i + C.shift := fun i => by
    obtain ⟨a, k, ha₀, ha, rfl⟩ := hsplit i
    rw [show a + k * n + n = a + (k + 1) * n by ring, hp a _ ha₀ ha.le, hp a k ha₀ ha.le,
      add_smul, one_smul, add_assoc]
  refine ⟨⟨n, p, C.shift, hn0, C.shift_cong, hper, fun i => ?_, hinj, fun i h => ?_⟩,
    j, e, f, hU, hhole, hn.symm, rfl, ?_, fun k hk hk' => ?_⟩
  · obtain ⟨a, k, ha₀, ha, rfl⟩ := hsplit i
    rw [show a + k * n + 1 = a + 1 + k * n by ring, hp (a + 1) k (by omega) (by omega),
      hp a k ha₀ ha.le, add_sub_add_right_eq_sub]
    exact hqstep a ha₀ ha
  · -- turning back would need a period of at most two steps and no translation
    obtain ⟨k, hk⟩ := hinj (i + 2) i (by rw [show p (i + 2) = p i from h])
    have hk2 : k * (n : ℤ) = 2 := by omega
    have hkpos : 0 < k := pos_of_mul_pos_left (by omega) (Int.natCast_nonneg n)
    have hn2 : n ≤ 2 := by
      have := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg n)
      omega
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · have h2 := hper i
      have h3 := hper (i + 1)
      simp only [Nat.cast_one] at h2 h3
      rw [show i + 2 = i + 1 + 1 by ring, h3, h2, add_assoc, add_eq_left] at h
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h4 h5
      have hw : C.shift = 0 :=
        Prod.ext (show C.shift.1 = 0 by omega) (show C.shift.2 = 0 by omega)
      refine hU.frame.1.ne_zero ?_
      have hc := C.periodic j
      rwa [hn, hw, add_zero, show j + ((1 + 2 : ℕ) : ℤ) = j + 3 by rfl, hlast, add_eq_left] at hc
    · have := hper i
      push_cast at this
      rw [h, left_eq_add] at this
      exact hsq ⟨hn, this⟩
  · change p 0 = _
    rw [show (0 : ℤ) = 0 + 0 * (n : ℤ) by simp, hp 0 0 le_rfl (by omega)]
    simp [q]
  · change k ≤ n at hk'
    change p k = _
    rw [show (k : ℤ) = k + 0 * (n : ℤ) by simp, hp k 0 (by omega) (by omega)]
    simp [q, hk.ne']

/-- A longer free turn with no hole in its strip is shortened by flipping its first corner. -/
theorem exists_flips (H : Set (ℤ × ℤ)) {C : Cycle N} {j : ℤ} {e f : ℤ × ℤ} {L : ℕ}
    (hL : 1 < L) (hU : C.IsTurn j e f L) (hfree : C.IsFree j e L)
    (hhole : ∀ k < L, ¬Blocked N H (C.stripCentre j e f k)) :
    ∃ C', Flips H C C' ∧ C'.IsTurn (j + 1) e f (L - 1) ∧ C'.IsFree (j + 1) e (L - 1) ∧
      ∀ k < L - 1, ¬Blocked N H (C'.stripCentre (j + 1) e f k) := by
  classical
  have hlen := hU.add_two_le
  have h2 : C.point (j + 2) = C.point j - f + e := by
    have := hU.base 1 (by omega)
    rw [show j + 1 + ((1 : ℕ) : ℤ) = j + 2 by push_cast; ring] at this
    simpa using this
  have hnew : C.point j + C.point (j + 2) - C.point (j + 1) = C.point j + e := by
    rw [h2, hU.point_succ]; abel
  have hq : ∀ i, ¬Cong N (C.point i) (C.point j + e) := fun i => by
    simpa using hfree 1 one_pos hL i
  have hclass : ∀ i, (C.length : ℤ) ∣ i - (j + 1) → Cong N
      (C.point (i - 1) + C.point (i + 1) - C.point i) (C.point j + e) := by
    rintro i ⟨k, hk⟩
    rw [show i - 1 = j + k * C.length by linear_combination hk,
      show i + 1 = j + 2 + k * C.length by linear_combination hk,
      show i = j + 1 + k * C.length by linear_combination hk,
      C.point_add_mul, C.point_add_mul, C.point_add_mul, ← hnew]
    convert C.cong_add_smul (C.point j + C.point (j + 2) - C.point (j + 1)) k using 1
    abel
  have hnot : ∀ i m : ℤ, (C.length : ℤ) ∣ i - (j + 1) → 0 < |m| → |m| < C.length →
      ¬(C.length : ℤ) ∣ i + m - (j + 1) := fun i m hi hm hm' h => by
    have hd : (C.length : ℤ) ∣ m := by
      have hd := dvd_sub h hi
      rwa [sub_sub_sub_cancel_right, add_sub_cancel_left] at hd
    rw [Int.eq_zero_of_abs_lt_dvd hd hm', abs_zero] at hm
    exact lt_irrefl 0 hm
  let p : ℤ → ℤ × ℤ := fun i =>
    if (C.length : ℤ) ∣ i - (j + 1) then C.point (i - 1) + C.point (i + 1) - C.point i
    else C.point i
  have hper : ∀ i, p (i + C.length) = p i + C.shift := fun i => by
    simp only [p, add_sub_right_comm i, dvd_add_self_right]
    split_ifs with h
    · rw [show i - 1 + (C.length : ℤ) = i + C.length - 1 by ring,
        show i + (C.length : ℤ) + 1 = i + 1 + C.length by ring,
        show i + (C.length : ℤ) - 1 = i - 1 + C.length by ring, C.periodic, C.periodic, C.periodic]
      abel
    · exact C.periodic i
  have hstep : ∀ i, IsStep (p (i + 1) - p i) := fun i => by
    simp only [p]
    split_ifs with h h' h'
    · exact absurd h (hnot i 1 h' one_pos (by simp; omega))
    · rw [show i + 1 - 1 = i by ring,
        show C.point i + C.point (i + 1 + 1) - C.point (i + 1) - C.point i =
          C.point (i + 1 + 1) - C.point (i + 1) by abel]
      exact C.step _
    · rw [show C.point (i + 1) - (C.point (i - 1) + C.point (i + 1) - C.point i) =
          C.point (i - 1 + 1) - C.point (i - 1) by rw [sub_add_cancel]; abel]
      exact C.step _
    · exact C.step i
  have hinj : ∀ i i', Cong N (p i) (p i') → ∃ k : ℤ, i = i' + k * C.length := fun i i' h => by
    simp only [p] at h
    split_ifs at h with a b b
    · obtain ⟨k, hk⟩ := dvd_sub a b
      exact ⟨k, by linear_combination hk⟩
    · exact absurd (h.symm.trans (hclass i a)) (hq i')
    · exact absurd (h.trans (hclass i' b)) (hq i)
    · exact C.injective _ _ h
  have hnb : ∀ i, p (i + 2) ≠ p i := fun i h => by
    simp only [p] at h
    split_ifs at h with a b b
    · exact hnot i 2 b two_pos (by simp; omega) a
    · exact hq i (by rw [← h]; exact hclass _ a)
    · exact hq (i + 2) (by rw [h]; exact hclass _ b)
    · exact C.no_backtrack i h
  set C' : Cycle N := ⟨C.length, p, C.shift, C.length_pos, C.shift_cong, hper, hstep, hinj, hnb⟩
  have hsame : ∀ m : ℕ, 0 < m → (m : ℤ) < C.length →
      C'.point (j + 1 + m) = C.point (j + 1 + m) := fun m hm hm' => by
    refine if_neg ?_
    exact hnot (j + 1) m (by simp) (by simpa using hm) (by rwa [Nat.abs_cast])
  have hone : C'.point (j + 1) = C.point j + e := by
    refine (if_pos (by simp)).trans ?_
    rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring, hnew]
  refine ⟨C', ⟨j + 1, ?_, ?_, ?_, rfl, rfl, fun i hi => if_pos hi, fun i hi => if_neg hi⟩,
    ⟨hU.frame, by omega, fun k hk => ?_, ?_⟩, fun k hk₀ hk i hc => ?_, fun k hk => ?_⟩
  · rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring, h2, hU.point_succ]
    intro he
    have he' : e = -f := by
      have : C.point j - f + e - (C.point j - f) = e := by abel
      rw [this] at he
      rw [he]; abel
    have := hU.frame.2.2
    subst he'
    rcases hU.frame.2.1 with rfl | rfl | rfl | rfl <;> simp at this
  · intro i
    rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring, hnew]
    exact hq i
  · convert hhole 0 (by omega) using 2
    rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring, h2, Cycle.stripCentre]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_smul]
    abel
  · rw [show j + 1 + 1 + (k : ℤ) = j + 1 + (k + 1 : ℕ) by push_cast; ring,
      hsame (k + 1) (by omega) (by omega), hU.base (k + 1) (by omega), hone]
    push_cast
    rw [add_smul, one_smul]
    abel
  · rw [show j + 1 + ((L - 1 : ℕ) : ℤ) + 2 = j + 1 + (L + 1 : ℕ) by omega,
      hsame (L + 1) (by omega) (by omega),
      show j + 1 + ((L + 1 : ℕ) : ℤ) = j + L + 2 by push_cast; ring, hU.last, hone,
      show (L : ℤ) = ((L - 1 : ℕ) : ℤ) + 1 by omega, add_smul, one_smul]
    abel
  · rw [hone] at hc
    have hk1 : C.point j + e + (k : ℤ) • e = C.point j + ((k + 1 : ℕ) : ℤ) • e := by
      push_cast; rw [add_smul, one_smul]; abel
    change Cong N (p i) _ at hc
    simp only [p] at hc
    split_ifs at hc with a
    · -- two points of the base would be congruent
      have h := ((hclass i a).symm.trans hc).sub (Cong.refl (N := N) (f + e))
      rw [hk1, show C.point j + e - (f + e) = C.point (j + 1) by rw [hU.point_succ]; abel,
        show C.point j + ((k + 1 : ℕ) : ℤ) • e - (f + e) = C.point (j + 1 + k) by
          rw [hU.base k (by omega)]; push_cast; rw [add_smul, one_smul]; abel] at h
      obtain ⟨m, hm⟩ := C.injective _ _ h
      rcases (show m ≤ -1 ∨ m = 0 ∨ 1 ≤ m by omega) with hm' | hm' | hm'
      · have := mul_le_mul_of_nonneg_right hm' (Int.natCast_nonneg C.length); omega
      · subst hm'; omega
      · have := mul_le_mul_of_nonneg_right hm' (Int.natCast_nonneg C.length); omega
    · rw [hk1] at hc
      exact hfree (k + 1) (by omega) (by omega) i hc
  · convert hhole (k + 1) (by omega) using 2
    rw [Cycle.stripCentre, Cycle.stripCentre, hone]
    push_cast
    simp only [mul_add, mul_one, add_smul, one_smul, two_smul]
    abel

/-- A cycle that is no staircase steps both against and along one direction. -/
lemma Cycle.exists_opposite_of_not_isStaircase {C : Cycle N} (h : ¬C.IsStaircase) :
    ∃ f, IsStep f ∧ (∃ i, C.point (i + 1) = C.point i - f) ∧
      ∃ i, C.point (i + 1) = C.point i + f := by
  by_contra hno
  push Not at hno
  apply h
  have key : ∀ d i i', C.point (i + 1) - C.point i = d → C.point (i' + 1) - C.point i' ≠ -d :=
    fun d i i' hd hd' => hno d (hd ▸ C.step i)
      ⟨i', by rw [sub_eq_iff_eq_add'.1 hd', sub_eq_add_neg]⟩ i (sub_eq_iff_eq_add'.1 hd)
  have hF : IsFrame (1, 0) ((0 : ℤ), (1 : ℤ)) := ⟨.inl rfl, .inr (.inr (.inl rfl)), by simp⟩
  by_cases h1 : ∃ i, C.point (i + 1) - C.point i = (-1, 0) <;>
    by_cases h2 : ∃ i, C.point (i + 1) - C.point i = (0, -1)
  · refine ⟨_, _, hF.neg_left.neg_right, fun i => ?_⟩
    obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
    rcases C.step i with g | g | g | g
    · exact absurd (by simpa using g) (key _ a i ha)
    · exact .inl (by simpa using g)
    · exact absurd (by simpa using g) (key _ b i hb)
    · exact .inr (by simpa using g)
  · refine ⟨_, _, hF.neg_left, fun i => ?_⟩
    obtain ⟨a, ha⟩ := h1; push Not at h2
    rcases C.step i with g | g | g | g
    · exact absurd (by simpa using g) (key _ a i ha)
    · exact .inl (by simpa using g)
    · exact .inr g
    · exact absurd g (h2 i)
  · refine ⟨_, _, hF.neg_right, fun i => ?_⟩
    obtain ⟨b, hb⟩ := h2; push Not at h1
    rcases C.step i with g | g | g | g
    · exact .inl g
    · exact absurd g (h1 i)
    · exact absurd (by simpa using g) (key _ b i hb)
    · exact .inr (by simpa using g)
  · refine ⟨_, _, hF, fun i => ?_⟩
    push Not at h1 h2
    rcases C.step i with g | g | g | g
    · exact .inl g
    · exact absurd g (h1 i)
    · exact .inr g
    · exact absurd g (h2 i)

/-- A free turn with no hole in its strip leads to a shorter cycle, unless the cycle is a square. -/
theorem exists_shorter (H : Set (ℤ × ℤ)) {C : Cycle N} {j : ℤ} {e f : ℤ × ℤ} {L : ℕ}
    (hU : C.IsTurn j e f L) (hfree : C.IsFree j e L)
    (hhole : ∀ k < L, ¬Blocked N H (C.stripCentre j e f k)) (hsq : ¬C.IsSquare) :
    ∃ C', Relation.ReflTransGen (Moves H) C C' ∧ C'.length < C.length := by
  induction L using Nat.strong_induction_on generalizing C j with
  | _ L ih =>
  rcases (show L = 1 ∨ 1 < L by have := hU.pos; omega) with rfl | hL
  · obtain ⟨C', hC'⟩ := exists_reduces H hU (hhole 0 one_pos) hsq
    obtain ⟨-, -, -, -, -, hlen, -⟩ := id hC'
    exact ⟨C', .single (.inr hC'), by omega⟩
  · obtain ⟨C₁, h₁, hU₁, hfree₁, hhole₁⟩ := exists_flips H hL hU hfree hhole
    obtain ⟨i, -, -, -, hlen, hshift, -⟩ := id h₁
    obtain ⟨C', hC', hlt⟩ := ih (L - 1) (by omega) hU₁ hfree₁ hhole₁
      (by simpa [Cycle.IsSquare, hlen, hshift] using hsq)
    exact ⟨C', .head (.inl h₁) hC', hlen ▸ hlt⟩

/-- With at most one hole, a cycle is a staircase, a square, or leads to a shorter one. -/
theorem isStaircase_or_isSquare_or_shorter (H : Set (ℤ × ℤ))
    (hH : ∀ a ∈ H, ∀ b ∈ H, Cong (N + N) a b) (hN : IsWide N) (C : Cycle N) :
    C.IsStaircase ∨ C.IsSquare ∨
      ∃ C', Relation.ReflTransGen (Moves H) C C' ∧ C'.length < C.length := by
  by_contra hno
  push Not at hno
  obtain ⟨hst, hsq, hirr⟩ := hno
  obtain ⟨f, hf, ⟨i, hi⟩, ⟨i', hi'⟩⟩ := C.exists_opposite_of_not_isStaircase hst
  obtain ⟨j, e, L, hU⟩ := C.exists_isTurn hf hi hi'
  have hblocked : ∀ {j : ℤ} {e f : ℤ × ℤ} {L : ℕ}, C.IsTurn j e f L → C.IsFree j e L →
      ∃ k < L, Blocked N H (C.stripCentre j e f k) := fun {j e f L} hU hfr => by
    by_contra hb
    push Not at hb
    obtain ⟨C', hC', hlt⟩ := exists_shorter H hU hfr hb hsq
    exact absurd hlt (hirr C' hC').not_gt
  obtain ⟨j₁, e₁, f₁, L₁, hU₁, hfr₁, -⟩ := hU.exists_free hN
  obtain ⟨k₁, hk₁, c₁, hc₁, hc₁'⟩ := hblocked hU₁ hfr₁
  -- a turn in the opposite direction, hence an edge on the far side of the hole
  obtain ⟨j₂, e₂, L₂, hU₂⟩ := C.exists_isTurn (f := -f₁) hU₁.frame.2.1.neg
    (i := j₁ + L₁ + 1) (i' := j₁)
    (by rw [sub_neg_eq_add, hU₁.point_last, sub_add_cancel,
      show j₁ + (L₁ : ℤ) + 1 + 1 = j₁ + L₁ + 2 by ring])
    (by rw [hU₁.point_succ, sub_eq_add_neg])
  obtain ⟨j₃, e₃, f₃, L₃, hU₃, hfr₃, hside⟩ := hU₂.exists_free hN
  obtain ⟨k₃, hk₃, c₃, hc₃, hc₃'⟩ := hblocked hU₃ hfr₃
  refine hsq (hU₁.isSquare_of_side hN hfr₁ hk₁ ?_)
  obtain ⟨a, ha⟩ := hside k₃ hk₃
  refine ⟨a, ha.trans ?_⟩
  rw [sub_neg_eq_add]
  exact (((hc₃'.symm).trans (hH _ hc₃ _ hc₁)).trans hc₁').add (Cong.refl f₁)

/-- With at most one hole, every cycle reduces to a staircase or to a square. -/
theorem exists_reflTransGen_moves (H : Set (ℤ × ℤ))
    (hH : ∀ a ∈ H, ∀ b ∈ H, Cong (N + N) a b) (hN : IsWide N) (C : Cycle N) :
    ∃ C', Relation.ReflTransGen (Moves H) C C' ∧ (C'.IsStaircase ∨ C'.IsSquare) := by
  induction hl : C.length using Nat.strong_induction_on generalizing C with
  | _ n ih =>
  rcases isStaircase_or_isSquare_or_shorter H hH hN C with h | h | ⟨C', hC', hlt⟩
  · exact ⟨C, .refl, .inl h⟩
  · exact ⟨C, .refl, .inr h⟩
  · obtain ⟨D, hD, hD'⟩ := ih C'.length (by omega) C' rfl
    exact ⟨D, hC'.trans hD, hD'⟩

/-- A square runs round one cell: its steps are `e, f, -e, -f` for a frame. -/
theorem Cycle.IsSquare.exists_frame {C : Cycle N} (h : C.IsSquare) :
    ∃ e f, IsFrame e f ∧ C.point 1 = C.point 0 + e ∧ C.point 2 = C.point 0 + e + f ∧
      C.point 3 = C.point 0 + f := by
  obtain ⟨hl, hw⟩ := h
  have h4 : C.point 4 = C.point 0 := by simpa [hl, hw] using C.periodic 0
  have hnb : ∀ i, C.point (i + 1 + 1) - C.point (i + 1) ≠ -(C.point (i + 1) - C.point i) :=
    fun i h' => C.no_backtrack i (by
      rw [neg_sub, sub_eq_iff_eq_add, sub_add_cancel] at h'
      rwa [show i + 2 = i + 1 + 1 by ring])
  obtain ⟨d0, hd0⟩ : ∃ d, C.point 1 - C.point 0 = d := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d, C.point 2 - C.point 1 = d := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d, C.point 3 - C.point 2 = d := ⟨_, rfl⟩
  have hs0 : IsStep d0 := hd0 ▸ C.step 0
  have hs1 : IsStep d1 := hd1 ▸ C.step 1
  have hs2 : IsStep d2 := hd2 ▸ C.step 2
  have hs3 : IsStep (-(d0 + d1 + d2)) := by
    have := C.step 3
    rw [show (3 : ℤ) + 1 = 4 by rfl, h4] at this
    convert this using 1
    rw [← hd0, ← hd1, ← hd2]
    abel
  have n1 : d1 ≠ -d0 := by
    have := hnb 0
    rwa [show (0 : ℤ) + 1 + 1 = 2 by rfl, show (0 : ℤ) + 1 = 1 by rfl, hd1, hd0] at this
  have n2 : d2 ≠ -d1 := by
    have := hnb 1
    rwa [show (1 : ℤ) + 1 + 1 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, hd2, hd1] at this
  obtain ⟨f', hF⟩ := IsFrame.exists_frame hs0
  have hcase : d2 = -d0 ∧ (d1 = f' ∨ d1 = -f') := by
    obtain ⟨hf, -, h0⟩ := hF
    rcases hs0 with rfl | rfl | rfl | rfl <;> rcases hs1 with rfl | rfl | rfl | rfl <;>
      rcases hs2 with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
      first
      | (simp at n1; done)
      | (simp at n2; done)
      | (simp at h0; done)
      | (simp [IsStep] at hs3; done)
      | simp
  refine ⟨d0, d1, ?_, by rw [← hd0]; abel, by rw [← hd0, ← hd1]; abel, ?_⟩
  · rcases hcase.2 with rfl | rfl
    exacts [hF.swap, hF.swap.neg_right]
  · have : C.point 3 = C.point 0 + (d0 + d1 + d2) := by rw [← hd0, ← hd1, ← hd2]; abel
    rw [this, hcase.1]; abel

end Canon.Skein.Torus.Lattice
