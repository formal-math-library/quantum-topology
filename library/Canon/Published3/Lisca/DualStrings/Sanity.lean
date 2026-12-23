/-
Tests of the dual strings.
-/
import Canon.Published3.Lisca.DualStrings
import Canon.Published3.Lisca.Subset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Dual strings, tested

The strings `(2)` and `(2)` are dual, and all dual strings arise from them by adding one to the
first entry of one string and putting a `2` in front of the other.  So the sums of the `aᵢ - 3` and
of the `bⱼ - 3` add up to `-2`, Lisca's lemma.
-/

namespace Published3.Lisca.DualStringsSanity

/-- The numerator of a string of integers at least `2` exceeds the denominator. -/
theorem pair_bounds {l : List ℤ} (h : ∀ x ∈ l, 2 ≤ x) :
    0 ≤ (Plumbing.chainPair l).2 ∧ (Plumbing.chainPair l).2 < (Plumbing.chainPair l).1 := by
  induction l with
  | nil => simp [Plumbing.chainPair]
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h1, h2⟩ := ih h.2
    rw [Plumbing.chainPair]
    refine ⟨by omega, ?_⟩
    nlinarith [h.1]

/-- The recursion `[x, a₁, …, aₙ]⁻ = x - 1 / [a₁, …, aₙ]⁻`. -/
theorem frac_cons (x : ℤ) {l : List ℤ} (h : ∀ x ∈ l, 2 ≤ x) :
    negContFrac (x :: l) = x - (negContFrac l)⁻¹ := by
  have h1 := pair_bounds h
  have h2 : ((Plumbing.chainPair l).1 : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : (Plumbing.chainPair l).1 ≠ 0)
  rw [negContFrac, negContFrac, Plumbing.chainFraction, Plumbing.chainFraction, Plumbing.chainPair,
    inv_div]
  push_cast
  field_simp

/-- The continued fraction of integers at least `2` is greater than one. -/
theorem inv_frac_nonneg {l : List ℤ} (h : ∀ x ∈ l, 2 ≤ x) :
    0 ≤ (negContFrac l)⁻¹ ∧ (negContFrac l)⁻¹ < 1 := by
  have h1 := pair_bounds h
  have h2 : (0 : ℚ) ≤ (Plumbing.chainPair l).2 := by exact_mod_cast h1.1
  have h3 : ((Plumbing.chainPair l).2 : ℚ) < (Plumbing.chainPair l).1 := by exact_mod_cast h1.2
  rw [negContFrac, Plumbing.chainFraction, inv_div]
  exact ⟨div_nonneg h2 (h2.trans h3.le), (div_lt_one (h2.trans_lt h3)).mpr h3⟩

/-- The value at the empty string is `0`, for infinity. -/
theorem frac_nil : negContFrac [] = 0 := by
  simp [negContFrac, Plumbing.chainFraction, Plumbing.chainPair]

/-- The continued fraction of a nonempty string is finite. -/
theorem inv_frac_pos {l : List ℤ} (h : ∀ x ∈ l, 2 ≤ x) (hl : l ≠ []) :
    0 < (negContFrac l)⁻¹ := by
  obtain ⟨x, m, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.forall_mem_cons] at h
  have h1 := inv_frac_nonneg h.2
  have h2 : (2 : ℚ) ≤ x := by exact_mod_cast h.1
  rw [frac_cons _ h.2, inv_pos]
  linarith

/-- Two strings are dual when the inverses of their continued fractions have the sum one. -/
theorem isDualPair_iff (a b : List ℤ) : IsDualPair a b ↔ (∀ x ∈ a, 2 ≤ x) ∧ (∀ x ∈ b, 2 ≤ x) ∧
    (negContFrac a)⁻¹ + (negContFrac b)⁻¹ = 1 := by
  refine and_congr_right fun ha => and_congr_right fun hb => ⟨?_, fun h => ?_⟩
  · rintro ⟨p, q, hq, hpq, -, h1, h2⟩
    have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    rw [h1, h2, inv_div, inv_div, ← add_div, add_sub_cancel, div_self hp]
  · have h1 := inv_frac_nonneg ha
    have h2 := inv_frac_nonneg hb
    have hr : 1 < negContFrac a := by
      have h3 : 0 < (negContFrac a)⁻¹ := by linarith
      exact (one_lt_inv₀ h3).mpr h1.2 |>.trans_eq (inv_inv _)
    have hden : (0 : ℚ) < (negContFrac a).den := by exact_mod_cast (negContFrac a).pos
    have hval : negContFrac a = ((negContFrac a).num : ℚ) / (((negContFrac a).den : ℤ) : ℚ) :=
      (Rat.num_div_den _).symm
    have hlt : ((negContFrac a).den : ℚ) < (negContFrac a).num := by
      rwa [hval, Int.cast_natCast, one_lt_div hden] at hr
    refine ⟨(negContFrac a).num, (negContFrac a).den, by exact_mod_cast (negContFrac a).pos,
      by exact_mod_cast hlt, (negContFrac a).isCoprime_num_den, hval, ?_⟩
    rw [← inv_inj, inv_div, sub_div, div_self (hden.trans hlt).ne', ← inv_div, ← hval]
    linarith

/-- Duality is symmetric. -/
theorem symm {a b : List ℤ} (h : IsDualPair a b) : IsDualPair b a := by
  rw [isDualPair_iff] at h ⊢
  exact ⟨h.2.1, h.1, by rw [add_comm, h.2.2]⟩

/-- Adding one to the first entry of one string and putting a `2` in front of the other gives dual
strings again. -/
theorem grow {x : ℤ} {a b : List ℤ} (h : IsDualPair (x :: a) b) :
    IsDualPair ((x + 1) :: a) (2 :: b) := by
  rw [isDualPair_iff, List.forall_mem_cons] at h ⊢
  obtain ⟨⟨hx, ha⟩, hb, h⟩ := h
  refine ⟨⟨by omega, ha⟩, List.forall_mem_cons.mpr ⟨le_rfl, hb⟩, ?_⟩
  have h1 := inv_frac_nonneg hb
  have hr : 0 < (negContFrac (x :: a))⁻¹ := by linarith
  rw [frac_cons _ ha, frac_cons _ hb, eq_sub_of_add_eq' h, frac_cons _ ha]
  rw [frac_cons _ ha, inv_pos] at hr
  push_cast
  rw [add_sub_right_comm]
  generalize (x : ℚ) - (negContFrac a)⁻¹ = r at hr ⊢
  have h2 : 2 - (1 - r⁻¹) = (r + 1) / r := by
    field_simp
    ring
  rw [h2, inv_div, ← one_div, ← add_div, add_comm, div_self (by linarith)]

/-- Taking a `2` off the front of one string and one off the first entry of the other, if that is
not `2`, gives dual strings. -/
theorem shrink {y : ℤ} {a b : List ℤ} (h : IsDualPair (2 :: a) (y :: b)) (hy : y ≠ 2) :
    IsDualPair a ((y - 1) :: b) := by
  rw [isDualPair_iff, List.forall_mem_cons, List.forall_mem_cons] at h
  obtain ⟨⟨-, ha⟩, ⟨hy2, hb⟩, h⟩ := h
  rw [isDualPair_iff, List.forall_mem_cons]
  refine ⟨ha, ⟨by omega, hb⟩, ?_⟩
  have h1 := inv_frac_nonneg ha
  have h2 := inv_frac_nonneg hb
  rw [frac_cons _ ha, frac_cons _ hb] at h
  rw [frac_cons _ hb]
  push_cast at h ⊢
  generalize (negContFrac a)⁻¹ = u at *
  rw [sub_right_comm]
  have hs : (1 : ℚ) < y - (negContFrac b)⁻¹ := by
    have : (2 : ℚ) ≤ y := by exact_mod_cast hy2
    linarith
  generalize (y : ℚ) - (negContFrac b)⁻¹ = s at *
  have h3 : (2 : ℚ) - u ≠ 0 := by linarith
  have h4 : s ≠ 0 := by linarith
  have h5 : s - 1 ≠ 0 := by linarith
  field_simp at h ⊢
  linarith

/-- All dual strings arise from `(2)` and `(2)` by repeating this step, in both ways. -/
theorem induction {R : List ℤ → List ℤ → Prop} (h0 : R [2] [2])
    (h1 : ∀ x a b, R (x :: a) b → R ((x + 1) :: a) (2 :: b))
    (h2 : ∀ x a b, R a (x :: b) → R (2 :: a) ((x + 1) :: b)) {a b : List ℤ}
    (h : IsDualPair a b) : R a b := by
  induction hn : a.length + b.length using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    obtain ⟨ha, hb, h3⟩ := (isDualPair_iff a b).mp h
    match a, b with
    | [], b =>
      have h4 := inv_frac_nonneg hb
      rw [frac_nil, inv_zero, zero_add] at h3
      exact absurd h3 h4.2.ne
    | x :: a, [] =>
      have h4 := inv_frac_nonneg ha
      rw [frac_nil, inv_zero, add_zero] at h3
      exact absurd h3 h4.2.ne
    | x :: a, y :: b =>
      rw [List.forall_mem_cons] at ha hb
      have hu := inv_frac_nonneg ha.2
      have hw := inv_frac_nonneg hb.2
      have hx2 : (2 : ℚ) ≤ x := by exact_mod_cast ha.1
      have hy2 : (2 : ℚ) ≤ y := by exact_mod_cast hb.1
      rw [frac_cons _ ha.2, frac_cons _ hb.2] at h3
      have h4 : ((x : ℚ) - (negContFrac a)⁻¹ - 1) * (y - (negContFrac b)⁻¹ - 1) = 1 := by
        have h5 : (x : ℚ) - (negContFrac a)⁻¹ ≠ 0 := by linarith
        have h6 : (y : ℚ) - (negContFrac b)⁻¹ ≠ 0 := by linarith
        generalize (x : ℚ) - (negContFrac a)⁻¹ = r at h3 h5 ⊢
        generalize (y : ℚ) - (negContFrac b)⁻¹ = s at h3 h6 ⊢
        field_simp at h3
        linarith
      by_cases hx : x = 2
      · subst hx
        by_cases hy : y = 2
        · subst hy
          push_cast at h4
          have h5 : a = [] := by
            by_contra h5
            nlinarith [inv_frac_pos ha.2 h5]
          have h6 : b = [] := by
            by_contra h6
            nlinarith [inv_frac_pos hb.2 h6]
          rwa [h5, h6]
        · have h4 := h2 (y - 1) a b (ih _ (by simp at hn ⊢; omega) (shrink h hy) rfl)
          rwa [sub_add_cancel] at h4
      · have hy : y = 2 := by
          by_contra hy
          have hx3 : (3 : ℚ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
          have hy3 : (3 : ℚ) ≤ y := by exact_mod_cast (by omega : 3 ≤ y)
          nlinarith
        subst hy
        have h4 := h1 (x - 1) a b (ih _ (by simp at hn ⊢; omega) (symm (shrink (symm h) hx)) rfl)
        rwa [sub_add_cancel] at h4

/-- The strings `(2)` and `(2)`, for `2 / 1` and `2 / (2 - 1)`, are dual. -/
theorem two_two : IsDualPair [2] [2] := by
  rw [isDualPair_iff, frac_cons 2 (by simp), frac_nil]
  norm_num

/-- The strings `(3, 2, 2)` of `7 / 3` and `(2, 4)` of `7 / 4` are dual. -/
theorem seven_three : IsDualPair [3, 2, 2] [2, 4] :=
  grow (symm (grow (grow two_two)))

/-- The string `(2, 2)` of `3 / 2` is not dual to itself. -/
theorem not_self : ¬ IsDualPair [2, 2] [2, 2] := by
  rw [isDualPair_iff, frac_cons 2 (by simp), frac_cons 2 (by simp), frac_nil]
  norm_num

/-- Lisca's lemma: for dual strings the sums of the `aᵢ - 3` and of the `bⱼ - 3` add up to `-2`. -/
theorem stringExcess_add {a b : List ℤ} (h : IsDualPair a b) :
    stringExcess a + stringExcess b = -2 := by
  refine induction (R := fun a b => stringExcess a + stringExcess b = -2) (by decide)
    (fun x a b h => ?_) (fun x a b h => ?_) h
  all_goals
    simp only [stringExcess, List.map_cons, List.sum_cons] at h ⊢
    omega

/-- Lisca's invariant of a subset is that of the string of the `-vᵢ · vᵢ`. -/
theorem stringExcess_ofFn {n : ℕ} (v : Fin n → Fin n → ℤ) :
    stringExcess (List.ofFn fun i => v i ⬝ᵥ v i) = excess v := by
  rw [stringExcess, List.map_ofFn, List.sum_ofFn]
  rfl

end Published3.Lisca.DualStringsSanity
