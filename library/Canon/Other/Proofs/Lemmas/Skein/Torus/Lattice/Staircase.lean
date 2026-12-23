import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Reduction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Staircases of the lattice

Along a staircase with steps `a` and `b` the height `p ↦ ⟪p, a + b⟫` grows by one at each step. A
translate by periods that is another lift stays strictly on one side, measured by `⟪p, a - b⟫`,
and on the same side as for the straight line of the same translation. So straightening linearly
keeps the curve embedded, and the translation of a staircase is primitive.
-/

namespace Canon.Skein.Torus.Lattice

/-- The dot product of two lattice points. -/
def dot (v p : ℤ × ℤ) : ℤ := v.1 * p.1 + v.2 * p.2

/-- The dot product is additive in the point. -/
lemma dot_add (v p q : ℤ × ℤ) : dot v (p + q) = dot v p + dot v q := by
  simp [dot]; ring

/-- The dot product respects differences of points. -/
lemma dot_sub (v p q : ℤ × ℤ) : dot v (p - q) = dot v p - dot v q := by
  simp [dot]; ring

/-- The dot product respects multiples of points. -/
lemma dot_smul (v p : ℤ × ℤ) (k : ℤ) : dot v (k • p) = k * dot v p := by
  simp [dot]; ring

/-- The steps of a frame have height one and lie at height `± 1` across. -/
lemma IsFrame.dot_step {a b : ℤ × ℤ} (h : IsFrame a b) :
    dot (a + b) a = 1 ∧ dot (a + b) b = 1 ∧ dot (a - b) a = 1 ∧ dot (a - b) b = -1 := by
  obtain ⟨ha, hb, h0⟩ := h
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | (simp at h0; done)
    | simp [dot]

/-- The height and the cross coordinate of a frame determine a point. -/
lemma IsFrame.eq_zero_of_dot {a b p : ℤ × ℤ} (h : IsFrame a b) (h1 : dot (a + b) p = 0)
    (h2 : dot (a - b) p = 0) : p = 0 := by
  obtain ⟨ha, hb, h0⟩ := h
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | (simp at h0; done)
    | (simp [dot] at h1 h2; ext <;> simp <;> omega)

/-- The height and the cross coordinate of a point have the same parity. -/
lemma even_dot_add_dot (a b p : ℤ × ℤ) :
    Even (dot (a + b) p + dot (a - b) p) := by
  refine ⟨dot a p, ?_⟩
  simp [dot]; ring

namespace Cycle

variable {N : ℤ × ℤ} {C : Cycle N} {a b : ℤ × ℤ}

/-- Along a staircase the height grows by one at each step. -/
lemma dot_height_succ (hF : IsFrame a b)
    (hs : ∀ i, C.point (i + 1) - C.point i = a ∨ C.point (i + 1) - C.point i = b) (i : ℤ) :
    dot (a + b) (C.point (i + 1)) = dot (a + b) (C.point i) + 1 := by
  obtain ⟨h1, h2, -, -⟩ := hF.dot_step
  rcases hs i with h | h <;> rw [sub_eq_iff_eq_add'.1 h, dot_add] <;> omega

/-- The height of a vertex of a staircase. -/
lemma dot_height (hF : IsFrame a b)
    (hs : ∀ i, C.point (i + 1) - C.point i = a ∨ C.point (i + 1) - C.point i = b) (i m : ℤ) :
    dot (a + b) (C.point (i + m)) = dot (a + b) (C.point i) + m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← add_assoc, dot_height_succ hF hs, ih, add_assoc]
  | pred k ih =>
    have := dot_height_succ hF hs (i + (-(k : ℤ) - 1))
    rw [show i + (-(k : ℤ) - 1) + 1 = i + -(k : ℤ) by ring] at this
    omega

/-- The height of the translation of a staircase is its number of steps. -/
lemma dot_height_shift (hF : IsFrame a b)
    (hs : ∀ i, C.point (i + 1) - C.point i = a ∨ C.point (i + 1) - C.point i = b) :
    dot (a + b) C.shift = C.length := by
  have := dot_height hF hs 0 C.length
  rw [C.periodic, dot_add] at this
  omega

/-- A staircase is not closed in the plane. -/
lemma shift_ne_zero (hF : IsFrame a b)
    (hs : ∀ i, C.point (i + 1) - C.point i = a ∨ C.point (i + 1) - C.point i = b) :
    C.shift ≠ 0 := fun h => by
  have := dot_height_shift hF hs
  have := C.length_pos
  rw [h] at *
  simp [dot] at *
  omega

/-- How far a translate of a staircase by a period lies to the side. -/
def sideGap (C : Cycle N) (a b : ℤ × ℤ) (m : ℤ) (v : ℤ × ℤ) (i : ℤ) : ℤ :=
  dot (a - b) (C.point (i + m) - C.point i - v)

/-- A different lift of a staircase stays strictly on one side of it, the side on which the
straight line moved in the same way lies. -/
theorem sideGap_pos_or_neg (hF : IsFrame a b)
    (hs : ∀ i, C.point (i + 1) - C.point i = a ∨ C.point (i + 1) - C.point i = b) {m : ℤ}
    {v : ℤ × ℤ} (hv : Cong N v 0) (hm : dot (a + b) v = m)
    (hne : ∀ k : ℤ, ¬(m = k * C.length ∧ v = k • C.shift)) :
    ((∀ i, 0 < C.sideGap a b m v i) ∧
        (C.length : ℤ) * dot (a - b) v < m * dot (a - b) C.shift) ∨
      ((∀ i, C.sideGap a b m v i < 0) ∧
        m * dot (a - b) C.shift < (C.length : ℤ) * dot (a - b) v) := by
  set g := C.sideGap a b m v
  have hheight : ∀ i, dot (a + b) (C.point (i + m) - C.point i - v) = 0 := fun i => by
    rw [dot_sub, dot_sub, dot_height hF hs, hm]; ring
  have hg0 : ∀ i, g i ≠ 0 := fun i h => by
    have hz := hF.eq_zero_of_dot (hheight i) h
    have hc : Cong N (C.point (i + m)) (C.point i) := by
      rw [sub_eq_zero, sub_eq_iff_eq_add'] at hz
      rw [hz]
      simpa using (Cong.refl (N := N) (C.point i)).add hv
    obtain ⟨k, hk⟩ := C.injective _ _ hc
    refine hne k ⟨by omega, ?_⟩
    rw [show m = k * C.length by omega, C.point_add_mul, add_sub_cancel_left, sub_eq_zero] at hz
    exact hz.symm
  have heven : ∀ i, Even (g i) := fun i => by
    have := even_dot_add_dot a b (C.point (i + m) - C.point i - v)
    rwa [hheight, zero_add] at this
  have hdiff : ∀ i, |g (i + 1) - g i| ≤ 2 := fun i => by
    have e : g (i + 1) - g i = dot (a - b) (C.point (i + m + 1) - C.point (i + m)) -
        dot (a - b) (C.point (i + 1) - C.point i) := by
      simp only [g, sideGap, dot_sub, show i + 1 + m = i + m + 1 by ring]
      ring
    obtain ⟨-, -, h1, h2⟩ := hF.dot_step
    rw [e]
    rcases hs (i + m) with h | h <;> rcases hs i with h' | h' <;> rw [h, h', abs_le] <;> omega
  have hsign : ∀ i, (0 < g i ↔ 0 < g 0) := by
    have step : ∀ i, 0 < g (i + 1) ↔ 0 < g i := fun i => by
      obtain ⟨u, hu⟩ := heven i
      obtain ⟨w, hw⟩ := heven (i + 1)
      have := abs_le.1 (hdiff i)
      have := hg0 i
      have := hg0 (i + 1)
      omega
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ k ih => exact (step k).trans ih
    | pred k ih =>
      have := step (-(k : ℤ) - 1)
      rw [sub_add_cancel] at this
      exact this.symm.trans ih
  -- over one period the gaps add up to that of the straight line
  have hwindow : ∀ r : ℤ, ∑ i ∈ Finset.range C.length, (C.point (i + r) - C.point (i + 0)) =
      r • C.shift := fun r => by
    induction r using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h1 : ∑ i ∈ Finset.range C.length, (C.point ((i : ℤ) + (k + 1)) - C.point (i + k)) =
          C.shift := by
        have := Finset.sum_range_sub (fun i : ℕ => C.point ((i : ℤ) + k)) C.length
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at this
        rw [Finset.sum_congr rfl fun i _ => by
          rw [show (i : ℤ) + (k + 1) = i + 1 + k by ring], this,
          show (C.length : ℤ) + k = k + C.length by ring, C.periodic, add_sub_cancel_left]
      rw [add_smul, one_smul]
      conv_rhs => rw [← ih, ← h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by abel
    | pred k ih =>
      have h1 : ∑ i ∈ Finset.range C.length, (C.point ((i : ℤ) + -k) - C.point (i + (-k - 1))) =
          C.shift := by
        have := Finset.sum_range_sub (fun i : ℕ => C.point ((i : ℤ) + (-k - 1))) C.length
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at this
        rw [Finset.sum_congr rfl fun i _ => by
          rw [show (i : ℤ) + -k = i + 1 + (-k - 1) by ring], this,
          show (C.length : ℤ) + (-k - 1) = -k - 1 + C.length by ring, C.periodic,
          add_sub_cancel_left]
      rw [sub_smul, one_smul]
      conv_rhs => rw [← ih, ← h1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by abel
  have hsum : ∑ i ∈ Finset.range C.length, g i =
      m * dot (a - b) C.shift - C.length * dot (a - b) v := by
    have hlin : ∀ (s : Finset ℕ) (F : ℕ → ℤ × ℤ),
        ∑ i ∈ s, dot (a - b) (F i) = dot (a - b) (∑ i ∈ s, F i) := fun s F => by
      induction s using Finset.induction_on with
      | empty => simp [dot]
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, dot_add, ih]
    have hg : ∀ i : ℕ, g i =
        dot (a - b) (C.point (i + m) - C.point (i + 0)) - dot (a - b) v := fun i => by
      rw [add_zero]; exact dot_sub _ _ _
    rw [Finset.sum_congr rfl fun i _ => hg i, Finset.sum_sub_distrib, hlin, hwindow, dot_smul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne' : (Finset.range C.length).Nonempty := ⟨0, Finset.mem_range.2 C.length_pos⟩
  by_cases h0 : 0 < g 0
  · refine .inl ⟨fun i => (hsign i).2 h0, ?_⟩
    have := Finset.sum_pos (fun (i : ℕ) _ => (hsign i).2 h0) hne'
    omega
  · have hneg : ∀ i, g i < 0 := fun i => by
      have := hg0 i
      have := mt (hsign i).1 h0
      omega
    refine .inr ⟨hneg, ?_⟩
    have := Finset.sum_neg (fun (i : ℕ) _ => hneg i) hne'
    omega

/-- The translation of a staircase is not a proper multiple of a period. -/
theorem isCoprime_of_shift_eq (hF : IsFrame a b)
    (hs : ∀ i, C.point (i + 1) - C.point i = a ∨ C.point (i + 1) - C.point i = b) {p q : ℤ}
    (h : C.shift = (p * N.1, q * N.2)) : IsCoprime p q := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  set d := Int.gcd p q
  have hd0 : d ≠ 0 := fun hd => by
    obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 hd
    exact shift_ne_zero hF hs (by simp [h])
  obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p q
  obtain ⟨q', hq'⟩ := Int.gcd_dvd_right p q
  set v : ℤ × ℤ := (p' * N.1, q' * N.2)
  have hv : C.shift = (d : ℤ) • v := by
    rw [h]
    ext <;> simp [v]
    · linear_combination N.1 * hp'
    · linear_combination N.2 * hq'
  by_contra hd1
  have key := sideGap_pos_or_neg hF hs (m := dot (a + b) v) (v := v)
    ⟨by simp [v], by simp [v]⟩ rfl fun k hk => by
      rw [hv, smul_smul] at hk
      have hv0 : v ≠ 0 := fun h0 => shift_ne_zero hF hs (by simp [hv, h0])
      have h1 : k * d = 1 := by
        by_contra hne
        refine hv0 ?_
        obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hk.2
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2 h3
        exact Prod.ext ((mul_eq_zero.1 (show (k * d - 1) * v.1 = 0 by linarith)).resolve_left
          (sub_ne_zero.2 hne))
          ((mul_eq_zero.1 (show (k * d - 1) * v.2 = 0 by linarith)).resolve_left
          (sub_ne_zero.2 hne))
      rw [mul_comm] at h1
      have := Int.eq_one_of_mul_eq_one_right (by positivity) h1
      omega
  have hl := dot_height_shift hF hs
  rw [hv, dot_smul] at hl
  have : (C.length : ℤ) * dot (a - b) v = dot (a + b) v * dot (a - b) C.shift := by
    rw [hv, dot_smul, ← hl]; ring
  omega

end Cycle

end Canon.Skein.Torus.Lattice
