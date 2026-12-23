import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Cycle
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Innermost turns of a lattice cycle

Inside the strip of a turn that is not free lies a shorter turn, or else the strip ends in a unit
turn. So below every turn in the direction `f` there is a free turn, and the side of its strip
facing against `f` is an edge of the cycle.
-/

namespace Canon.Skein.Torus.Lattice.Cycle

variable {N : ℤ × ℤ} {C : Cycle N} {e f : ℤ × ℤ} {j : ℤ} {L : ℕ}

/-- A vertex reached from two vertices by the same number of steps gives congruent starts. -/
lemma cong_of_cong_add (C : Cycle N) {i i' m : ℤ}
    (h : Cong N (C.point (i + m)) (C.point (i' + m))) : Cong N (C.point i) (C.point i') := by
  simpa using C.cong_succ h (-m)

/-- The first vertex after a turn. -/
lemma IsTurn.point_succ (h : C.IsTurn j e f L) : C.point (j + 1) = C.point j - f := by
  simpa using h.base 0 (Nat.zero_le _)

/-- If the steps are `-f`, then `e` `L` times, then `f`, they make a turn. -/
lemma isTurn_of_steps (hF : IsFrame e f) (hL : 0 < L) (hfst : C.point (j + 1) = C.point j - f)
    (hmid : ∀ k : ℕ, k < L → C.point (j + 1 + k + 1) = C.point (j + 1 + k) + e)
    (hlst : C.point (j + L + 2) = C.point (j + 1 + L) + f) : C.IsTurn j e f L := by
  have hb : ∀ k : ℕ, k ≤ L → C.point (j + 1 + k) = C.point j - f + (k : ℤ) • e := fun k => by
    induction k with
    | zero => intro _; simpa using hfst
    | succ k ih =>
      intro hk
      rw [show j + 1 + ((k + 1 : ℕ) : ℤ) = j + 1 + k + 1 by push_cast; ring, hmid k (by omega),
        ih (by omega)]
      push_cast
      rw [add_smul, one_smul, add_assoc]
  refine ⟨hF, hL, hb, ?_⟩
  rw [hlst, hb L le_rfl]
  abel

/-- A cycle that steps both against `f` and along `f` has a turn in the direction `f`. -/
lemma exists_isTurn (C : Cycle N) (hf : IsStep f) {i i' : ℤ}
    (hi : C.point (i + 1) = C.point i - f) (hi' : C.point (i' + 1) = C.point i' + f) :
    ∃ j e L, C.IsTurn j e f L := by
  classical
  have hne : ∀ i, C.point (i + 1) = C.point i - f → C.point (i + 1) ≠ C.point i + f :=
    fun i h h' => hf.ne_neg (by rw [h, sub_eq_add_neg] at h'; exact (add_left_cancel h').symm)
  -- some step along `f` comes after the one against it
  have hex : ∃ m : ℕ, ∃ i, C.point (i + 1) = C.point i - f ∧
      C.point (i + m + 1 + 1) = C.point (i + m + 1) + f := by
    set a : ℤ := i - i'
    have hpos : 0 < (i' + (|a| + 1) * C.length) - i := by
      have := C.length_pos
      have h1 : (|a| + 1) * 1 ≤ (|a| + 1) * (C.length : ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      have := le_abs_self a
      omega
    refine ⟨((i' + (|a| + 1) * C.length) - i - 1).toNat, i, hi, ?_⟩
    rw [Int.toNat_of_nonneg (by omega),
      show i + (i' + (|a| + 1) * C.length - i - 1) + 1 = i' + (|a| + 1) * C.length by ring]
    have h := C.step_add_mul i' (|a| + 1) 1
    rw [sub_eq_iff_eq_add'] at h
    rw [h, hi', add_sub_cancel_left]
  obtain ⟨j, hj, hlast⟩ := Nat.find_spec hex
  set L := Nat.find hex
  have hvert : ∀ k : ℕ, k < L → C.point (j + 1 + k + 1) ≠ C.point (j + 1 + k) - f ∧
      C.point (j + 1 + k + 1) ≠ C.point (j + 1 + k) + f := by
    intro k hk
    constructor
    · intro h
      refine Nat.find_min hex (show L - k - 1 < L by omega) ⟨j + 1 + k, h, ?_⟩
      rw [show j + 1 + (k : ℤ) + ((L - k - 1 : ℕ) : ℤ) + 1 = j + L + 1 by omega]
      exact hlast
    · intro h
      refine Nat.find_min hex hk ⟨j, hj, ?_⟩
      rw [show j + (k : ℤ) + 1 = j + 1 + k by ring]
      exact h
  have hL : 0 < L := by
    by_contra h0
    have e0 : L = 0 := by omega
    refine C.no_backtrack j ?_
    have := hlast
    rw [e0] at this
    simp only [Nat.cast_zero, add_zero] at this
    rw [show j + 2 = j + 1 + 1 by ring, this, hj, sub_add_cancel]
  obtain ⟨e, he⟩ := IsFrame.exists_frame hf
  obtain ⟨h1, h2⟩ := hvert 0 hL
  simp only [Nat.cast_zero, add_zero] at h1 h2
  obtain ⟨e', hF, h0⟩ : ∃ e', IsFrame e' f ∧ C.point (j + 1 + 1) - C.point (j + 1) = e' := by
    rcases he.step_eq (C.step (j + 1)) with h | h | h | h
    · exact ⟨e, he, h⟩
    · exact ⟨-e, he.neg_left, h⟩
    · exact absurd (by rw [← h]; abel) h2
    · exact absurd (by rw [← neg_eq_iff_eq_neg.2 h]; abel) h1
  have hmid : ∀ k : ℕ, k < L → C.point (j + 1 + k + 1) = C.point (j + 1 + k) + e' := by
    intro k hk
    induction k with
    | zero => simp only [Nat.cast_zero, add_zero]; rw [← h0]; abel
    | succ k ih =>
      have hp := ih (by omega)
      obtain ⟨n1, n2⟩ := hvert (k + 1) hk
      rw [show j + 1 + ((k + 1 : ℕ) : ℤ) = j + 1 + k + 1 by push_cast; ring] at n1 n2 ⊢
      rcases hF.step_eq (C.step (j + 1 + k + 1)) with h | h | h | h
      · rw [← h]; abel
      · refine absurd ?_ (C.no_backtrack (j + 1 + k))
        rw [show j + 1 + (k : ℤ) + 2 = j + 1 + k + 1 + 1 by ring,
          sub_eq_iff_eq_add.1 h, hp]
        abel
      · exact absurd (by rw [← h]; abel) n2
      · exact absurd (by rw [← neg_eq_iff_eq_neg.2 h]; abel) n1
  refine ⟨j, e', L, isTurn_of_steps hF hL hj hmid ?_⟩
  rw [show j + (L : ℤ) + 2 = j + L + 1 + 1 by ring, hlast,
    show j + 1 + (L : ℤ) = j + L + 1 by ring]

/-- A straight walk inside the strip ends in a corner turned along `f`, or reaches the end. -/
lemma exists_run (hF : IsFrame e f) {g : ℤ → ℤ × ℤ} (hs : ∀ t, IsStep (g (t + 1) - g t))
    (hnb : ∀ t, g (t + 2) ≠ g t) {M : ℕ} (hM : 0 < M) (h1 : g 1 = g 0 + e)
    (hdown : ∀ m : ℕ, 0 < m → m < M → g m = g 0 + (m : ℤ) • e → g (m + 1) ≠ g m - f) :
    (∀ m : ℕ, m ≤ M → g m = g 0 + (m : ℤ) • e) ∨
    ∃ m : ℕ, 0 < m ∧ m < M ∧ (∀ l : ℕ, l ≤ m → g l = g 0 + (l : ℤ) • e) ∧
      g (m + 1) = g 0 + (m : ℤ) • e + f := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · refine .inl fun m hm => ?_
      interval_cases m <;> simp [h1]
    rcases ih hMpos (fun m h h' => hdown m h (by omega)) with h | ⟨m, a, b, c, d⟩
    · have hprev : g M = g ((M : ℤ) - 1) + e := by
        obtain ⟨p, rfl⟩ : ∃ p, M = p + 1 := ⟨M - 1, by omega⟩
        rw [show ((p + 1 : ℕ) : ℤ) - 1 = (p : ℕ) by push_cast; ring, h p (by omega),
          h (p + 1) le_rfl]
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rcases hF.step_eq (hs M) with hd | hd | hd | hd
      · refine .inl fun m hm => ?_
        rcases Nat.lt_or_ge m (M + 1) with hlt | hge
        · exact h m (by omega)
        · rw [show m = M + 1 by omega]
          push_cast
          rw [sub_eq_iff_eq_add'.1 hd, h M le_rfl, add_smul, one_smul, add_assoc]
      · refine absurd ?_ (hnb (M - 1))
        rw [show (M : ℤ) - 1 + 2 = M + 1 by ring, sub_eq_iff_eq_add'.1 hd, hprev]
        abel
      · refine .inr ⟨M, hMpos, by omega, h, ?_⟩
        rw [sub_eq_iff_eq_add'.1 hd, h M le_rfl]
      · exact absurd (by rw [sub_eq_iff_eq_add'.1 hd, sub_eq_add_neg])
          (hdown M hMpos (by omega) (h M le_rfl))
    · exact .inr ⟨m, a, by omega, c, d⟩

/-- A vertex on the closing row of a strip has no neighbour in the base. -/
lemma IsTurn.not_down (hN : IsWide N) (hU : C.IsTurn j e f L) {i : ℤ} {k : ℕ} (hk₀ : 0 < k)
    (hk : k < L) (hi : Cong N (C.point i) (C.point j + (k : ℤ) • e)) :
    C.point (i + 1) ≠ C.point i - f ∧ C.point (i - 1) ≠ C.point i - f := by
  have key : ∀ m : ℤ, C.point (i + m) = C.point i - f →
      Cong N (C.point i) (C.point (j + 1 + k - m)) := fun m h => by
    refine C.cong_of_cong_add (m := m) ?_
    rw [sub_add_cancel, h, hU.base k hk.le, sub_add_eq_add_sub]
    exact hi.sub (Cong.refl f)
  constructor
  · intro h
    have h' := key 1 h
    obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    rw [show j + 1 + ((p + 1 : ℕ) : ℤ) - 1 = j + 1 + p by push_cast; ring,
      hU.base p (by omega)] at h'
    refine IsFrame.not_cong_add hN hU.frame ?_
    have h2 := (hi.symm.trans h').sub (Cong.refl (N := N) (C.point j - f + (p : ℤ) • e))
    rw [sub_self] at h2
    convert h2 using 1
    push_cast
    rw [add_smul, one_smul]
    abel
  · intro h
    have h' := key (-1) (by rw [← h]; rfl)
    rw [show j + 1 + (k : ℤ) - -1 = j + 1 + (k + 1 : ℕ) by push_cast; ring,
      hU.base (k + 1) (by omega)] at h'
    refine IsFrame.not_cong_add hN hU.frame.neg_left ?_
    have h2 := (hi.symm.trans h').sub
      (Cong.refl (N := N) (C.point j - f + ((k + 1 : ℕ) : ℤ) • e))
    rw [sub_self] at h2
    convert h2 using 1
    push_cast
    rw [add_smul, one_smul]
    abel

end Canon.Skein.Torus.Lattice.Cycle

namespace Canon.Skein.Torus.Lattice.Cycle

variable {N : ℤ × ℤ} {C : Cycle N} {e f : ℤ × ℤ} {j : ℤ} {L : ℕ}

/-- A turn whose first interior row is entered at its start carries a unit turn at that end. -/
lemma IsTurn.left_corner (hN : IsWide N) (hU : C.IsTurn j e f L) {i a σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hi : Cong N (C.point i) (C.point j + e))
    (ha : a + σ = i) (haj : Cong N (C.point a) (C.point j)) :
    C.point (j - 1) = C.point j + e := by
  have hd : Cong N (C.point (j + σ) - C.point j) e := by
    rw [← C.step_congr haj σ, ha]
    simpa using hi.sub haj
  rcases hσ with rfl | rfl
  · rw [hU.point_succ, sub_sub_cancel_left] at hd
    refine absurd ?_ (IsFrame.not_cong_add hN hU.frame)
    simpa [add_comm] using hd.symm.sub (Cong.refl (-f))
  · have h := IsFrame.eq_of_cong hN (d := C.point (j - 1) - C.point j)
      (by simpa using (C.step (j - 1)).neg) hU.frame.1 hd
    rw [← h]
    abel

/-- A turn whose last interior row is entered at its end carries a unit turn at that end. -/
lemma IsTurn.right_corner (hN : IsWide N) (hU : C.IsTurn j e f L) {i a σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hi : Cong N (C.point i) (C.point j + ((L : ℤ) - 1) • e))
    (ha : a + σ = i) (haj : Cong N (C.point a) (C.point j + (L : ℤ) • e)) :
    C.point (j + L + 3) = C.point (j + L + 2) - e := by
  rw [← hU.last] at haj
  have hd : Cong N (C.point (j + L + 2 + σ) - C.point (j + L + 2)) (-e) := by
    rw [← C.step_congr haj σ, ha]
    convert hi.sub haj using 1
    rw [hU.last, sub_smul, one_smul]
    abel
  have hprev : C.point (j + L + 2) - C.point (j + L + 1) = f := by
    rw [hU.last, show j + (L : ℤ) + 1 = j + 1 + L by ring, hU.base L le_rfl]
    abel
  rcases hσ with rfl | rfl
  · have h := IsFrame.eq_of_cong hN (d := C.point (j + L + 2 + 1) - C.point (j + L + 2))
      (C.step _) hU.frame.1.neg hd
    rw [sub_eq_iff_eq_add'] at h
    rw [show j + (L : ℤ) + 3 = j + L + 2 + 1 by ring, h, sub_eq_add_neg]
  · rw [show j + (L : ℤ) + 2 + -1 = j + L + 1 by ring, ← neg_sub (C.point (j + L + 2)), hprev]
      at hd
    refine absurd ?_ (IsFrame.not_cong_add hN hU.frame.neg_left)
    simpa [add_comm, ← sub_eq_add_neg] using hd.symm.sub (Cong.refl (-f))

/-- Below every turn lies a free turn, and the sides of its strip facing against the direction of
the given one are edges of the cycle. -/
theorem IsTurn.exists_free (hN : IsWide N) (hU : C.IsTurn j e f L) :
    ∃ j' e' f' L', C.IsTurn j' e' f' L' ∧ C.IsFree j' e' L' ∧
      ∀ k < L', C.HasSide (C.stripCentre j' e' f' k - f) := by
  classical
  induction L using Nat.strong_induction_on generalizing j e with
  | _ L ih =>
  by_cases hfree : C.IsFree j e L
  · refine ⟨j, e, f, L, hU, hfree, fun k hk => ⟨j + 1 + k, ?_⟩⟩
    have h1 := hU.base k hk.le
    have h2 := hU.base (k + 1) hk
    rw [show j + 1 + ((k + 1 : ℕ) : ℤ) = j + 1 + k + 1 by push_cast; ring] at h2
    rw [h1, h2, stripCentre]
    convert Cong.refl (N := N + N) _ using 1
    push_cast
    rw [add_smul, add_smul, one_smul, two_mul, add_smul]
    abel
  -- the unit turn at either end of the strip
  have left : C.point (j - 1) = C.point j + e → ∃ j' e' f' L', C.IsTurn j' e' f' L' ∧
      C.IsFree j' e' L' ∧ ∀ k < L', C.HasSide (C.stripCentre j' e' f' k - f) := by
    intro hp
    refine ⟨j - 1, -f, e, 1, isTurn_of_steps hU.frame.swap.neg_left one_pos ?_ ?_ ?_,
      fun k a b => by omega, fun k hk => ⟨j + 1, ?_⟩⟩
    · rw [sub_add_cancel, hp, add_sub_cancel_right]
    · intro k hk
      rw [show k = 0 by omega, show j - 1 + 1 + ((0 : ℕ) : ℤ) = j by simp, hU.point_succ,
        sub_eq_add_neg]
    · have h := hU.base 1 hU.pos
      simp only [Nat.cast_one, one_smul] at h
      rw [show j - 1 + ((1 : ℕ) : ℤ) + 2 = j + 1 + 1 by push_cast; ring, h,
        show j - 1 + 1 + ((1 : ℕ) : ℤ) = j + 1 by push_cast; ring, hU.point_succ]
    · have h := hU.base 1 hU.pos
      simp only [Nat.cast_one, one_smul] at h
      rw [show k = 0 by omega, stripCentre, hp, hU.point_succ, h]
      convert Cong.refl (N := N + N) _ using 1
      simp only [Nat.cast_zero, mul_zero, zero_add, one_smul]
      abel
  have right : C.point (j + L + 3) = C.point (j + L + 2) - e → ∃ j' e' f' L',
      C.IsTurn j' e' f' L' ∧ C.IsFree j' e' L' ∧
      ∀ k < L', C.HasSide (C.stripCentre j' e' f' k - f) := by
    intro hp
    obtain ⟨p, rfl⟩ : ∃ p, L = p + 1 := ⟨L - 1, by have := hU.pos; omega⟩
    have h1 := hU.base p (by omega)
    rw [show j + 1 + (p : ℤ) = j + ((p + 1 : ℕ) : ℤ) by push_cast; ring] at h1
    have h2 := hU.base (p + 1) le_rfl
    refine ⟨j + (p + 1 : ℕ), f, -e, 1, isTurn_of_steps hU.frame.swap.neg_right one_pos ?_ ?_ ?_,
      fun k a b => by omega, fun k hk => ⟨j + (p + 1 : ℕ), ?_⟩⟩
    · rw [show j + ((p + 1 : ℕ) : ℤ) + 1 = j + 1 + (p + 1 : ℕ) by ring, h2, h1]
      push_cast
      rw [add_smul, one_smul]
      abel
    · intro k hk
      rw [show k = 0 by omega,
        show j + ((p + 1 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ) + 1 = j + (p + 1 : ℕ) + 2 by
          push_cast; ring, hU.last,
        show j + ((p + 1 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ) = j + 1 + (p + 1 : ℕ) by push_cast; ring, h2]
      abel
    · rw [show j + ((p + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) + 2 = j + (p + 1 : ℕ) + 3 by push_cast; ring,
        hp, show j + ((p + 1 : ℕ) : ℤ) + 1 + ((1 : ℕ) : ℤ) = j + (p + 1 : ℕ) + 2 by
          push_cast; ring, sub_eq_add_neg]
    · rw [show k = 0 by omega, stripCentre,
        show j + ((p + 1 : ℕ) : ℤ) + 1 = j + 1 + (p + 1 : ℕ) by ring, h2, h1]
      convert Cong.refl (N := N + N) _ using 1
      push_cast
      rw [add_smul, one_smul]
      abel
  -- the least occupied place inside the strip
  have hex : ∃ k : ℕ, 0 < k ∧ k < L ∧ ∃ i, Cong N (C.point i) (C.point j + (k : ℤ) • e) := by
    simpa [IsFree] using hfree
  obtain ⟨hk₀, hkL, i, hi⟩ := Nat.find_spec hex
  set k := Nat.find hex
  obtain ⟨hn1, hn2⟩ := hU.not_down hN hk₀ hkL hi
  have hback : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → C.point (i + σ) = C.point i - e →
      k = 1 ∧ C.point (j - 1) = C.point j + e := by
    intro σ hσ h
    have hprev : Cong N (C.point (i + σ)) (C.point j + ((k : ℤ) - 1) • e) := by
      rw [h]
      convert hi.sub (Cong.refl e) using 1
      rw [sub_smul, one_smul]
      abel
    have hk1 : k = 1 := by
      by_contra hne
      refine Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, by omega, i + σ, ?_⟩
      rwa [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    refine ⟨hk1, hU.left_corner hN (i := i) (a := i + σ) (σ := -σ) (by omega) ?_ (by ring) ?_⟩
    · simpa [hk1] using hi
    · simpa [hk1] using hprev
  -- otherwise the walk leaves along `e` on one side and along `f` on the other
  have walk : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → C.point (i + σ) = C.point i + e →
      C.point (i - σ) = C.point i + f →
      ∃ j' e' f' L', C.IsTurn j' e' f' L' ∧ C.IsFree j' e' L' ∧
        ∀ k < L', C.HasSide (C.stripCentre j' e' f' k - f) := by
    intro σ hσ he hf
    have hstep : ∀ t, IsStep (C.point (i + σ * (t + 1)) - C.point (i + σ * t)) := fun t => by
      rcases hσ with rfl | rfl
      · simpa [one_mul, add_assoc] using C.step (i + t)
      · have h := (C.step (i + -1 * (t + 1))).neg
        rw [neg_sub, show i + -1 * (t + 1) + 1 = i + -1 * t by ring] at h
        simpa [neg_sub] using h.neg.neg
    have hnb : ∀ t, C.point (i + σ * (t + 2)) ≠ C.point (i + σ * t) := fun t => by
      rcases hσ with rfl | rfl
      · simpa [one_mul, add_assoc] using C.no_backtrack (i + t)
      · intro h
        refine C.no_backtrack (i + -1 * (t + 2)) ?_
        rw [show i + -1 * (t + 2) + 2 = i + -1 * t by ring, h]
    obtain ⟨M, hM⟩ : ∃ M, L = k + M := ⟨L - k, by omega⟩
    rcases exists_run (g := fun t => C.point (i + σ * t)) hU.frame hstep hnb (M := M)
      (by omega) (by simpa using he) (fun m hm₀ hm hg => by
        simp only [mul_zero, add_zero] at hg
        have hc : Cong N (C.point (i + σ * m)) (C.point j + ((k + m : ℕ) : ℤ) • e) := by
          rw [hg]
          convert hi.add (Cong.refl ((m : ℤ) • e)) using 1
          · push_cast; rw [add_smul, add_assoc]
        obtain ⟨n1, n2⟩ := hU.not_down hN (by omega) (show k + m < L by omega) hc
        rcases hσ with rfl | rfl
        · simpa [mul_add, add_assoc] using n1
        · simpa [mul_add, sub_eq_add_neg, add_assoc] using n2)
      with hall | ⟨m, hm₀, hm, hl, htop⟩
    · obtain ⟨p, rfl⟩ : ∃ p, M = p + 1 := ⟨M - 1, by omega⟩
      have ha := hall (p + 1) le_rfl
      have hb := hall p (by omega)
      simp only [mul_zero, add_zero] at ha hb
      refine right (hU.right_corner hN (i := i + σ * p) (a := i + σ * (p + 1 : ℕ)) (σ := -σ)
        (by omega) ?_ (by push_cast; ring) ?_)
      · rw [hb]
        convert hi.add (Cong.refl ((p : ℤ) • e)) using 1
        rw [hM]; push_cast; rw [add_assoc, ← add_smul]; congr 2; ring
      · rw [ha]
        convert hi.add (Cong.refl (((p + 1 : ℕ) : ℤ) • e)) using 1
        rw [hM]; push_cast; rw [add_assoc, ← add_smul]
    · simp only [mul_zero, add_zero] at hl htop
      rcases hσ with rfl | rfl
      · refine ih m (by omega) (j := i - 1) (e := e) (isTurn_of_steps hU.frame hm₀ ?_ ?_ ?_)
        · rw [sub_add_cancel, hf, add_sub_cancel_right]
        · intro l hl'
          have a := hl l (by omega)
          have b := hl (l + 1) hl'
          simp only [one_mul] at a b
          rw [show i - 1 + 1 + (l : ℤ) + 1 = i + (l + 1 : ℕ) by push_cast; ring, b,
            show i - 1 + 1 + (l : ℤ) = i + l by ring, a]
          push_cast
          rw [add_smul, one_smul, add_assoc]
        · have a := hl m le_rfl
          simp only [one_mul] at a htop
          rw [show i - 1 + (m : ℤ) + 2 = i + (m + 1) by ring, htop,
            show i - 1 + 1 + (m : ℤ) = i + m by ring, a]
      · refine ih m (by omega) (j := i - m - 1) (e := -e)
          (isTurn_of_steps hU.frame.neg_left hm₀ ?_ ?_ ?_)
        · have a := hl m le_rfl
          rw [show i + -1 * (m : ℤ) = i - m by ring] at a
          rw [show i + -1 * ((m : ℤ) + 1) = i - m - 1 by ring] at htop
          rw [sub_add_cancel, a, htop, add_sub_cancel_right]
        · intro l hl'
          have a := hl (m - l) (by omega)
          have b := hl (m - l - 1) (by omega)
          rw [show i + -1 * ((m - l : ℕ) : ℤ) = i - m - 1 + 1 + l by omega] at a
          rw [show i + -1 * ((m - l - 1 : ℕ) : ℤ) = i - m - 1 + 1 + l + 1 by omega] at b
          rw [a, b]
          rw [show ((m - l : ℕ) : ℤ) = ((m - l - 1 : ℕ) : ℤ) + 1 by omega, add_smul, one_smul]
          abel
        · rw [show i - m - 1 + (m : ℤ) + 2 = i - -1 by ring, hf,
            show i - m - 1 + 1 + (m : ℤ) = i by ring]
  rcases hU.frame.step_eq (C.step i) with h | h | h | h
  · have h' : C.point (i + 1) = C.point i + e := sub_eq_iff_eq_add'.1 h
    have hstep : IsStep (C.point (i - 1) - C.point i) := by simpa using (C.step (i - 1)).neg
    rcases hU.frame.step_eq hstep with g | g | g | g
    · refine absurd ?_ (C.no_backtrack (i - 1))
      rw [show i - 1 + 2 = i + 1 by ring, h', sub_eq_iff_eq_add'.1 g]
    · exact left (hback (-1) (.inr rfl)
        (by rw [← sub_eq_add_neg, sub_eq_iff_eq_add'.1 g, sub_eq_add_neg])).2
    · exact walk 1 (.inl rfl) h' (sub_eq_iff_eq_add'.1 g)
    · exact absurd (by rw [sub_eq_iff_eq_add'.1 g, sub_eq_add_neg]) hn2
  · exact left (hback 1 (.inl rfl) (by rw [sub_eq_iff_eq_add'.1 h, sub_eq_add_neg])).2
  · have h' : C.point (i + 1) = C.point i + f := sub_eq_iff_eq_add'.1 h
    have hstep : IsStep (C.point (i - 1) - C.point i) := by simpa using (C.step (i - 1)).neg
    rcases hU.frame.step_eq hstep with g | g | g | g
    · refine walk (-1) (.inr rfl) ?_ ?_
      · rw [← sub_eq_add_neg]; exact sub_eq_iff_eq_add'.1 g
      · rw [sub_neg_eq_add]; exact h'
    · exact left (hback (-1) (.inr rfl)
        (by rw [← sub_eq_add_neg, sub_eq_iff_eq_add'.1 g, sub_eq_add_neg])).2
    · refine absurd ?_ (C.no_backtrack (i - 1))
      rw [show i - 1 + 2 = i + 1 by ring, h', sub_eq_iff_eq_add'.1 g]
    · exact absurd (by rw [sub_eq_iff_eq_add'.1 g, sub_eq_add_neg]) hn2
  · exact absurd (by rw [sub_eq_iff_eq_add'.1 h, sub_eq_add_neg]) hn1

end Canon.Skein.Torus.Lattice.Cycle
