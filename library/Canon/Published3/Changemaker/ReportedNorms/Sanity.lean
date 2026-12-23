import Canon.Lemmas.Links3.Changemaker.LargestChange
import Canon.Published3.Changemaker.ReportedNorms
import Mathlib.Data.Fin.VecNotation

/-!
# Tests of reported standard bases

* A changemaker without tight or gappy vectors is determined by its report.
* Reported norms beyond the length of the changemaker say nothing.
* A gappy vector of the given form is gappy, and the form is unique; its norm.
* The first family of the source for vectors that are just right, and an example with a gappy
  vector.
* A tight vector is not reported.
-/

namespace Published3.ReportedNormsSanity

open Finset Changemaker

variable {n : ℕ} {σ σ' : Fin (n + 1) → ℤ} {E : Finset (Fin (n + 1))} {l : List (ℕ × ℕ)}

/-- **A changemaker is determined** by the norms of its standard basis if all vectors are just
right. -/
theorem eq_of_isReportedBy (h : IsChangemaker σ) (h' : IsChangemaker σ') (hl : IsReportedBy σ ∅ l)
    (hl' : IsReportedBy σ' ∅ l) : σ = σ' := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain rfl | hi := eq_or_ne i 0
    · rw [h.zero_eq, h'.zero_eq]
    obtain ⟨h1, h2⟩ := hl i hi (notMem_empty i)
    obtain ⟨h3, h4⟩ := hl' i hi (notMem_empty i)
    have h5 : changeSet σ i = changeSet σ' i := by
      ext b
      rw [mem_changeSet_iff h h1 h2, mem_changeSet_iff h' h3 h4]
    rw [← (changeSet_spec h h1.1).2.1, ← (changeSet_spec h' h3.1).2.1, ← h5]
    exact sum_congr rfl fun b hb => ih b (mem_Iio.1 ((changeSet_spec h h1.1).1 hb))

/-- A vector that is just right is `-eᵢ + eᵢ₋₁ + ⋯`, with as many terms as its norm says. -/
theorem standardVector_of_isReportedBy (h : IsChangemaker σ) (hl : IsReportedBy σ E l)
    {i : Fin (n + 1)} (hi : i ≠ 0) (hE : i ∉ E) {N : ℕ} (hN : l.lookup (i : ℕ) = some N)
    (b : Fin (n + 1)) :
    standardVector σ i b = if b = i then -1 else if b < i ∧ (i : ℕ) < b + N then 1 else 0 := by
  obtain ⟨h1, h2⟩ := hl i hi hE
  rw [hN, Option.getD_some] at h2
  simp only [standardVector_apply h h1.1, mem_changeSet_iff h h1 h2]

/-- A vector without a reported norm is `eᵢ₋₁ - eᵢ`. -/
theorem standardVector_of_lookup_eq_none (h : IsChangemaker σ) (hl : IsReportedBy σ E l)
    {i : Fin n} (hE : i.succ ∉ E) (hN : l.lookup (i.succ : ℕ) = none) :
    standardVector σ i.succ = Pi.single i.castSucc 1 - Pi.single i.succ 1 := by
  obtain ⟨h1, h2⟩ := hl i.succ (Fin.succ_ne_zero i) hE
  rw [hN, Option.getD_none] at h2
  funext b
  have h3 : b < i.succ ∧ (i.succ : ℕ) < b + 2 ↔ b = i.castSucc := by
    have h4 : (i.castSucc : ℕ) = i := rfl
    rw [Fin.lt_def, Fin.ext_iff, h4, Fin.val_succ]
    omega
  simp only [standardVector_apply h h1.1, mem_changeSet_iff h h1 h2, h3, Pi.sub_apply,
    Pi.single_apply]
  by_cases hb : b = i.succ
  · simp [hb, Fin.castSucc_lt_succ.ne']
  · simp [hb]

/-- Entries beyond the length of the changemaker say nothing. -/
theorem isReportedBy_cons {a : ℕ × ℕ} (ha : n < a.1) :
    IsReportedBy σ E (a :: l) ↔ IsReportedBy σ E l := by
  refine forall_congr' fun i => ?_
  have h : ((i : ℕ) == a.1) = false := beq_false_of_ne (by omega)
  rw [List.lookup_cons, h]

/-- A vector of the given form is not tight. -/
theorem not_isTight {g : Fin (n + 1)} {k j : ℕ} (hg : IsGappyWith σ g k j) : ¬ IsTight σ g := by
  intro ht
  have h0 : (0 : Fin (n + 1)) ≠ g := fun h => by
    have := hg.lt_right
    simp [← h] at this
  have h1 := hg.standardVector_apply 0
  rw [standardVector, if_pos ht, if_neg h0] at h1
  simp [Finset.sum_apply, Pi.single_apply, h0] at h1
  split_ifs at h1 <;> omega

/-- The coins that make up `σ_g`. -/
theorem mem_changeSet (h : IsChangemaker σ) {g : Fin (n + 1)} {k j : ℕ} (hg : IsGappyWith σ g k j)
    (i : Fin (n + 1)) : i ∈ changeSet σ g ↔ (i : ℕ) = k ∨ j ≤ i ∧ i < g := by
  have h1 := hg.standardVector_apply i
  rw [standardVector_apply h (not_isTight hg)] at h1
  by_cases hi : i = g
  · subst hi
    have h2 : i ∉ changeSet σ i := fun h2 => by
      simpa using (changeSet_spec h (not_isTight hg)).1 h2
    have h3 := hg.lt_left
    have h4 := hg.lt_right
    simp only [h2, lt_irrefl, and_false, or_false, false_iff]
    omega
  · rw [if_neg hi, if_neg hi] at h1
    split_ifs at h1 with h2 h3 h3 <;> simp_all

/-- A vector of the given form is gappy. -/
theorem isGappy (h : IsChangemaker σ) {g : Fin (n + 1)} {k j : ℕ} (hg : IsGappyWith σ g k j) :
    IsGappy σ g := by
  refine ⟨not_isTight hg, fun hc => ?_⟩
  have h1 := hg.lt_left
  have h2 := hg.lt_right
  have hm := mem_changeSet h hg
  have h3 : (⟨k + 1, by omega⟩ : Fin (n + 1)) ∈ changeSet σ g :=
    hc.out (x := ⟨k, by omega⟩) (y := ⟨j, by omega⟩) (by simp [hm]) (by simp [hm, Fin.lt_def, h2])
      ⟨by simp [Fin.le_def], by simp [Fin.le_def, h1.le]⟩
  rw [hm] at h3
  simp only at h3
  omega

/-- The form determines the indices. -/
theorem isGappyWith_unique (h : IsChangemaker σ) {g : Fin (n + 1)} {k j k' j' : ℕ}
    (hg : IsGappyWith σ g k j) (hg' : IsGappyWith σ g k' j') : k = k' ∧ j = j' := by
  have hm (i : Fin (n + 1)) := (mem_changeSet h hg i).symm.trans (mem_changeSet h hg' i)
  have h1 := hg.lt_left
  have h2 := hg.lt_right
  have h1' := hg'.lt_left
  have h2' := hg'.lt_right
  have e (a : ℕ) (ha : a < g) : a = k ∨ j ≤ a ∧ a < g ↔ a = k' ∨ j' ≤ a ∧ a < g :=
    hm ⟨a, by omega⟩
  have e1 := e k (by omega)
  have e2 := e k' (by omega)
  have e3 := e j (by omega)
  have e4 := e j' (by omega)
  omega

/-- The norm of the gappy vector. -/
theorem norm_gappy (h : IsChangemaker σ) {g : Fin (n + 1)} {k j : ℕ} (hg : IsGappyWith σ g k j) :
    standardVector σ g ⬝ᵥ standardVector σ g = ((g : ℕ) - j + 2 : ℕ) := by
  have h1 := hg.lt_left
  have h2 := hg.lt_right
  have h3 : changeSet σ g = insert ⟨k, by omega⟩ (Ico ⟨j, by omega⟩ g) := by
    ext i
    simp [mem_changeSet h hg, Fin.ext_iff, Fin.le_def]
  rw [norm_standardVector h (not_isTight hg), h3, card_insert_of_notMem, Fin.card_Ico]
  simp [Fin.le_def]
  omega

section Examples

/-- A criterion that can be decided, for the smallest indices `a i` of the vectors `vᵢ`. -/
theorem isReportedBy_of (a : Fin (n + 1) → Fin (n + 1))
    (h : ∀ i, i ≠ 0 → i ∉ E → (¬ IsTight σ i ∧ changeSet σ i = Ico (a i) i) ∧
      standardVector σ i ⬝ᵥ standardVector σ i = ((l.lookup (i : ℕ)).getD 2 : ℕ)) :
    IsReportedBy σ E l := fun i hi hE => by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h i hi hE
  refine ⟨⟨h1, ?_⟩, h3⟩
  rw [h2, coe_Ico]
  exact Set.ordConnected_Ico

/-- The first member of the first family of the source: all vectors are just right, and
`|v₂| = |v₃| = |v₄| = 3`, `|v₅| = 5`. -/
theorem isReportedBy_first :
    IsReportedBy ![1, 1, 2, 3, 5, 11] ∅ [(2, 3), (3, 3), (4, 3), (5, 5)] :=
  isReportedBy_of ![0, 0, 0, 1, 2, 1] (by decide +kernel)

/-- A gappy vector: `v₅ = -e₅ + e₄ + e₁`. -/
theorem isGappyWith_example : IsGappyWith ![1, 1, 2, 2, 5, 6] 5 1 4 :=
  ⟨by decide, by decide, by decide +kernel⟩

/-- The other vectors of this example. -/
theorem isReportedBy_example : IsReportedBy ![1, 1, 2, 2, 5, 6] {5} [(2, 3), (4, 4)] :=
  isReportedBy_of ![0, 0, 0, 2, 1, 0] (by decide +kernel)

/-- Its gappy vector has no report. -/
theorem not_isReportedBy_gappy : ¬ IsReportedBy ![1, 1, 2, 2, 5, 6] ∅ l := fun h => by
  have h1 := (h 5 (by decide) (notMem_empty _)).1.2
  rw [show changeSet ![1, 1, 2, 2, 5, 6] 5 = {1, 4} by decide +kernel] at h1
  have h2 := h1.out (x := 1) (by simp) (y := 4) (by simp)
  have h3 : (2 : Fin 6) ∈ (({1, 4} : Finset (Fin 6)) : Set (Fin 6)) := h2 ⟨by decide, by decide⟩
  simp at h3

/-- A tight vector has no report. -/
theorem not_isReportedBy_tight : ¬ IsReportedBy ![1, 2] ∅ l := fun h =>
  (h 1 (by decide) (notMem_empty _)).1.1 (by decide)

/-- The norm of this vector is reported wrongly. -/
theorem not_isReportedBy_nil : ¬ IsReportedBy ![1, 1, 2] ∅ [] := fun h => by
  have h1 := (h 2 (by decide) (notMem_empty _)).2
  exact absurd h1 (by decide +kernel)

/-- The vector `v₁ = -e₁ + e₀` is not gappy. -/
theorem not_isGappyWith_pair : ¬ IsGappyWith ![1, 1] 1 0 2 := fun h => absurd h.lt_right (by decide)

/-- The vector `v₃ = -e₃ + e₂ + e₁` is not gappy. -/
theorem not_isGappyWith_justRight (k j : ℕ) : ¬ IsGappyWith ![1, 1, 2, 3] 3 k j := fun h => by
  have h1 := h.lt_left
  have h2 : j < 3 := h.lt_right
  obtain rfl : k = 0 := by omega
  have h3 := h.standardVector_apply 0
  rw [show standardVector ![1, 1, 2, 3] 3 0 = 0 by decide +kernel] at h3
  simp at h3

end Examples

end Published3.ReportedNormsSanity
