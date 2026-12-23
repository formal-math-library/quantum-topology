import Canon.Skein.Algebra.WeightFiltration
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Fintype

/-!
# Tests for the graded lexicographic order of multisets

Values on multisets of natural numbers; the empty multiset is least; over a linear order the
relation compares sizes and then the greatest element of the two differences, and it is a
strict total order.
-/

namespace WeightFiltrationSanity

/-- `{2, 2} ≺ {3, 1}`: same size, and `3` is the largest curve not possessed by `{2, 2}`. -/
theorem isGradedLexLT_two_two : Multiset.IsGradedLexLT ({2, 2} : Multiset ℕ) {3, 1} :=
  Or.inr ⟨rfl, 0, {2, 2}, {3, 1}, by decide, (zero_add _).symm, (zero_add _).symm,
    fun y hy => ⟨3, by simp, by simp at hy; omega⟩⟩

/-- `{5} ≺ {1, 1}`: more components is larger, whatever the curves. -/
theorem isGradedLexLT_card : Multiset.IsGradedLexLT ({5} : Multiset ℕ) {1, 1} :=
  Or.inl (by simp)

/-- Not `{3, 1} ≺ {2, 2}`. -/
theorem not_isGradedLexLT_three_one : ¬Multiset.IsGradedLexLT ({3, 1} : Multiset ℕ) {2, 2} := by
  rintro (h | ⟨-, X, Y, Z, -, hXY, hXZ, hYZ⟩)
  · simp at h
  · have h3 : (3 : ℕ) ∈ X + Y := by rw [← hXY]; simp
    rcases Multiset.mem_add.1 h3 with h | h
    · have : (3 : ℕ) ∈ X + Z := Multiset.mem_add.2 (Or.inl h)
      rw [← hXZ] at this; simp at this
    · obtain ⟨z, hz, h3z⟩ := hYZ 3 h
      have : z ∈ X + Z := Multiset.mem_add.2 (Or.inr hz)
      rw [← hXZ] at this; simp at this; omega

/-- The empty multiset is `≺`-least: `∅ ≺ s` for `s ≠ ∅`, and never `s ≺ ∅`. -/
theorem isGradedLexLT_zero {α : Type*} [Preorder α] (s : Multiset α) :
    (s ≠ 0 → Multiset.IsGradedLexLT 0 s) ∧ ¬Multiset.IsGradedLexLT s 0 := by
  refine ⟨fun hs => Or.inl (by simpa [Multiset.card_pos] using hs), ?_⟩
  rintro (h | ⟨-, X, Y, Z, hZ, -, hXZ, -⟩)
  · simp at h
  · exact hZ (add_eq_zero.1 hXZ.symm).2

section GradedLex

variable {α : Type*} [LinearOrder α]

/-- Over a linear order, `s` lies below `t` in the Dershowitz–Manna order exactly when `s ≠ t` and
the greatest element of the two differences `(s - t) + (t - s)` belongs to `t - s`. -/
theorem isDershowitzMannaLT_iff_greatest (s t : Multiset α) :
    Multiset.IsDershowitzMannaLT s t ↔
      s ≠ t ∧ ∃ a ∈ t - s, ∀ b ∈ (s - t) + (t - s), b ≤ a := by
  constructor
  · rintro ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩
    obtain ⟨m, hmZ, hm⟩ := Multiset.exists_max_image (s := Z) id (by simpa using hZ)
    have hY : ∀ y ∈ Y, y < m := fun y hy => by
      obtain ⟨z, hz, hyz⟩ := hYZ y hy
      exact hyz.trans_le (hm z hz)
    refine ⟨fun h => ?_, m, ?_, fun b hb => ?_⟩
    · exact (hY m ((add_left_cancel h).symm ▸ hmZ)).false
    · rw [add_tsub_add_eq_tsub_left, Multiset.mem_sub,
        Multiset.count_eq_zero_of_notMem fun h => (hY m h).false, Multiset.count_pos]
      exact hmZ
    · rw [add_tsub_add_eq_tsub_left, add_tsub_add_eq_tsub_left, Multiset.mem_add] at hb
      rcases hb with hb | hb
      · exact (hY b (Multiset.mem_of_le (Multiset.sub_le_self _ _) hb)).le
      · exact hm b (Multiset.mem_of_le (Multiset.sub_le_self _ _) hb)
  · rintro ⟨-, a, ha, hmax⟩
    refine ⟨s ∩ t, s - t, t - s, fun h => by simp [h] at ha,
      by rw [add_comm, Multiset.sub_add_inter], ?_, fun y hy => ⟨a, ha, ?_⟩⟩
    · rw [add_comm, Multiset.inter_comm, Multiset.sub_add_inter]
    · refine (hmax y (Multiset.mem_add.2 (Or.inl hy))).lt_of_ne fun hya => ?_
      rw [hya, Multiset.mem_sub] at hy
      rw [Multiset.mem_sub] at ha
      exact lt_asymm hy ha

/-- Over a linear order, `s ≺ t` in the graded-lexicographic order exactly when `t` has more
elements, or as many, `s ≠ t`, and the greatest element of the two differences lies in `t - s`. -/
theorem isGradedLexLT_iff_greatest (s t : Multiset α) :
    Multiset.IsGradedLexLT s t ↔ Multiset.card s < Multiset.card t ∨
      (Multiset.card s = Multiset.card t ∧ s ≠ t ∧
        ∃ a ∈ t - s, ∀ b ∈ (s - t) + (t - s), b ≤ a) := by
  rw [Multiset.IsGradedLexLT, isDershowitzMannaLT_iff_greatest]

/-- Two distinct multisets over a linear order are comparable in the Dershowitz–Manna order:
the greatest element of their symmetric difference lies in exactly one of the two differences. -/
theorem isDershowitzMannaLT_total {s t : Multiset α} (h : s ≠ t) :
    Multiset.IsDershowitzMannaLT s t ∨ Multiset.IsDershowitzMannaLT t s := by
  have hne : (s - t) + (t - s) ≠ 0 := fun h0 => by
    obtain ⟨h1, h2⟩ := add_eq_zero.1 h0
    exact h (le_antisymm (tsub_eq_zero_iff_le.1 h1) (tsub_eq_zero_iff_le.1 h2))
  obtain ⟨a, ha, hmax⟩ := Multiset.exists_max_image (s := (s - t) + (t - s)) id hne
  rcases Multiset.mem_add.1 ha with ha' | ha'
  · refine Or.inr ((isDershowitzMannaLT_iff_greatest t s).2
      ⟨h.symm, a, ha', fun b hb => hmax b ?_⟩)
    rwa [add_comm]
  · exact Or.inl ((isDershowitzMannaLT_iff_greatest s t).2
      ⟨h, a, ha', fun b hb => hmax b hb⟩)

/-- Over a linear order the graded-lexicographic relation on multisets is a strict total order:
irreflexive, transitive, and any two distinct multisets are comparable. -/
theorem isGradedLexLT_strictTotal :
    (∀ s : Multiset α, ¬ s.IsGradedLexLT s) ∧
      (∀ s t u : Multiset α, s.IsGradedLexLT t → t.IsGradedLexLT u → s.IsGradedLexLT u) ∧
      ∀ s t : Multiset α, s.IsGradedLexLT t ∨ s = t ∨ t.IsGradedLexLT s := by
  refine ⟨fun s h => ?_, fun s t u h₁ h₂ => ?_, fun s t => ?_⟩
  · rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · exact ((isDershowitzMannaLT_iff_greatest s s).1 h).1 rfl
  · rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inl (e₂ ▸ h₁)
    · exact Or.inl (e₁ ▸ h₂)
    · exact Or.inr ⟨e₁.trans e₂, h₁.trans h₂⟩
  · rcases lt_trichotomy (Multiset.card s) (Multiset.card t) with h | h | h
    · exact Or.inl (Or.inl h)
    · by_cases hst : s = t
      · exact Or.inr (Or.inl hst)
      · rcases isDershowitzMannaLT_total hst with h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))

/-- Among multisets of the same size the comparison is by the greatest element of the two
differences: `{4, 2, 2} ≺ {4, 3, 1}` (the differences are `{2, 2}` and `{3, 1}`), while adding a
common curve changes nothing. -/
theorem isGradedLexLT_common :
    Multiset.IsGradedLexLT ({4, 2, 2} : Multiset ℕ) {4, 3, 1} ∧
      ¬ Multiset.IsGradedLexLT ({4, 3, 1} : Multiset ℕ) {4, 2, 2} := by
  have h : Multiset.IsGradedLexLT ({4, 2, 2} : Multiset ℕ) {4, 3, 1} :=
    Or.inr ⟨rfl, {4}, {2, 2}, {3, 1}, by decide, rfl, rfl,
      fun y hy => ⟨3, by simp, by simp at hy; omega⟩⟩
  exact ⟨h, fun h' => isGradedLexLT_strictTotal.1 _ (isGradedLexLT_strictTotal.2.1 _ _ _ h h')⟩

end GradedLex

end WeightFiltrationSanity
