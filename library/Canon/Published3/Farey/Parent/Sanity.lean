import Canon.Published3.Farey.Parent
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Tests for Farey parents

The fraction `2 / 3` has the parents `1 / 2` and `1 / 1`, and `-2 / 3` has the parents `-1 / 1` and
`-1 / 2`.  A fraction that is not an integer has exactly two parents, one on each side, with smaller
denominators, and it is their mediant.  The integers and `∞` have no parents, nor has a vector that
is not primitive.
-/

namespace Published3.FareyParentSanity

open Farey

/-- The parents of `2 / 3` are `1 / 2` and `1 / 1`. -/
theorem isParent_three_two (p : ℤ × ℤ) : IsParent p (3, 2) ↔ p = (2, 1) ∨ p = (1, 1) := by
  obtain ⟨a, b⟩ := p
  rw [IsParent, Prod.mk.injEq, Prod.mk.injEq]
  dsimp only
  omega

/-- The parents of `-2 / 3` are `-1 / 1` and `-1 / 2`. -/
theorem isParent_three_neg_two (p : ℤ × ℤ) : IsParent p (3, -2) ↔ p = (1, -1) ∨ p = (2, -1) := by
  obtain ⟨a, b⟩ := p
  rw [IsParent, Prod.mk.injEq, Prod.mk.injEq]
  dsimp only
  omega

/-- The integers and `∞` have no parents. -/
theorem not_isParent_int (p : ℤ × ℤ) (n : ℤ) :
    ¬ IsParent p (1, n) ∧ ¬ IsParent p (-1, n) ∧ ¬ IsParent p (0, n) := by
  simp only [IsParent]
  omega

/-- A multiple of a vector has no parents. -/
theorem not_isParent_smul (k : ℤ) (hk : ¬ IsUnit k) (p v : ℤ × ℤ) : ¬ IsParent p (k • v) := by
  rintro ⟨-, h⟩
  refine hk (isUnit_of_mul_isUnit_left (y := p.1 * v.2 - p.2 * v.1) (Int.isUnit_iff_natAbs_eq.2 ?_))
  rw [← h, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
  ring_nf

/-- The vectors `v` and `-v` have the same parents up to sign. -/
theorem isParent_neg (p v : ℤ × ℤ) : IsParent (-p) (-v) ↔ IsParent p v := by
  simp only [IsParent, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]
  omega

/-- With `p` the vector `v - p` is a parent of `v`, on the other side. -/
theorem isParent_sub {p v : ℤ × ℤ} (h : IsParent p v) :
    IsParent (v - p) v ∧
      (v - p).1 * v.2 - (v - p).2 * v.1 = -(p.1 * v.2 - p.2 * v.1) := by
  have e : (v - p).1 * v.2 - (v - p).2 * v.1 = -(p.1 * v.2 - p.2 * v.1) := by
    rw [Prod.fst_sub, Prod.snd_sub]
    ring
  refine ⟨⟨?_, ?_⟩, e⟩
  · rw [Prod.fst_sub]
    have := h.1
    omega
  · rw [e, Int.natAbs_neg]
    exact h.2

/-- Test helper: exactly one parent has the determinant `1`. -/
theorem existsUnique_isParent_det {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (h : 1 < v.1.natAbs) :
    ∃! p, IsParent p v ∧ p.1 * v.2 - p.2 * v.1 = 1 := by
  have key : ∀ w : ℤ × ℤ, IsCoprime w.1 w.2 → 1 < w.1 →
      ∃! p, IsParent p w ∧ p.1 * w.2 - p.2 * w.1 = 1 := by
    rintro ⟨q, a⟩ ⟨s, t, hst⟩ hq
    dsimp only at hst hq
    have hdet : (t % q) * a - (-s - a * (t / q)) * q = 1 := by
      rw [Int.emod_def, ← hst]
      ring
    have h0 := Int.emod_nonneg t (show q ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos t (show 0 < q by omega)
    have h2 : t % q ≠ 0 := by
      intro h
      rw [h, zero_mul, zero_sub, ← neg_mul] at hdet
      have := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ hdet)
      omega
    refine ⟨(t % q, -s - a * (t / q)), ⟨⟨Or.inl ⟨by dsimp only; omega, h1⟩, by
      dsimp only; rw [hdet]; rfl⟩, hdet⟩, ?_⟩
    rintro ⟨q', a'⟩ ⟨⟨hp, -⟩, hp'⟩
    dsimp only at hp hp'
    obtain ⟨k, hk⟩ : q ∣ q' - t % q := by
      refine IsCoprime.dvd_of_dvd_mul_right (z := a) ⟨s, t, hst⟩ ⟨a' - (-s - a * (t / q)), ?_⟩
      linear_combination hp' - hdet
    have hp1 : 0 < q' ∧ q' < q := by omega
    have hk0 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with h3 | h3
      · have : q * k ≤ -q := by nlinarith
        omega
      · have : q ≤ q * k := by nlinarith
        omega
    rw [hk0, mul_zero, sub_eq_zero] at hk
    rw [hk, Prod.mk.injEq]
    refine ⟨rfl, mul_right_cancel₀ (show q ≠ 0 by omega) ?_⟩
    rw [hk] at hp'
    linear_combination hdet - hp'
  rcases lt_or_ge 1 v.1 with h' | h'
  · exact key v hv h'
  · obtain ⟨p, ⟨hp, hp'⟩, hu⟩ := key (-v) hv.neg_neg (by rw [Prod.fst_neg]; omega)
    refine ⟨-p, ⟨(isParent_neg _ _).1 (by rwa [neg_neg p]), ?_⟩, fun r hr => ?_⟩
    · rw [Prod.fst_neg, Prod.snd_neg] at hp' ⊢
      linear_combination hp'
    · rw [← hu (-r) ⟨(isParent_neg r v).2 hr.1, ?_⟩, neg_neg r]
      rw [Prod.fst_neg, Prod.snd_neg, Prod.fst_neg, Prod.snd_neg]
      linear_combination hr.2

/-- **A fraction in lowest terms that is not an integer has exactly two parents**, and it is their
mediant. -/
theorem exists_isParent_iff {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (h : 1 < v.1.natAbs) :
    ∃ p r : ℤ × ℤ, p ≠ r ∧ p + r = v ∧ ∀ s, IsParent s v ↔ s = p ∨ s = r := by
  obtain ⟨p, ⟨hp, hp1⟩, hu⟩ := existsUnique_isParent_det hv h
  have hr := isParent_sub hp
  refine ⟨p, v - p, fun e => ?_, add_sub_cancel p v, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · have := hr.2
    rw [← e] at this
    omega
  · rcases Int.natAbs_eq (s.1 * v.2 - s.2 * v.1) with h1 | h1
    · exact .inl (hu s ⟨hs, by rw [h1, hs.2]; rfl⟩)
    · refine .inr ?_
      rw [← hu (v - s) ⟨(isParent_sub hs).1, by rw [(isParent_sub hs).2, h1, hs.2]; rfl⟩,
        sub_sub_cancel]
  · rintro (rfl | rfl)
    exacts [hp, hr.1]

/-- The two parents of a fraction are neighbours, they have smaller denominators, and they lie on
the two sides of the fraction: the one with the determinant `1` is the smaller fraction. -/
theorem isParent_mediant {p v : ℤ × ℤ} (h : IsParent p v) :
    p.1.natAbs < v.1.natAbs ∧ (p.1 * (v - p).2 - p.2 * (v - p).1).natAbs = 1 ∧
      ((p.2 : ℚ) / p.1 < v.2 / v.1 ↔ p.1 * v.2 - p.2 * v.1 = 1) := by
  obtain ⟨h, h'⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · rw [← h', Prod.fst_sub, Prod.snd_sub]
    ring_nf
  · have h1 : (0 : ℚ) < p.1 * v.1 := by
      exact_mod_cast (by rcases h with h | h <;> nlinarith : 0 < p.1 * v.1)
    have h2 : (p.1 : ℚ) ≠ 0 := left_ne_zero_of_mul h1.ne'
    have h3 : (v.1 : ℚ) ≠ 0 := right_ne_zero_of_mul h1.ne'
    have h5 : (v.2 : ℚ) / v.1 - p.2 / p.1 =
        ((p.1 * v.2 - p.2 * v.1 : ℤ) : ℚ) / (p.1 * v.1) := by
      field_simp
      push_cast
      ring
    rw [← sub_pos, h5, div_pos_iff_of_pos_right h1, Int.cast_pos]
    omega

end Published3.FareyParentSanity
