/-
Tests for Jones' normal form.
-/
import Canon.Published2.JonesNormalForm
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases

/-!
# Tests for Jones' normal form

The words in normal form in one and in two generators, and their number for up to four generators,
which is the dimension of the Temperley–Lieb algebra, a Catalan number.
-/

namespace Published2.JonesNormalForm.Sanity

/-- The possible first and last indices of a run, in lexicographic order. -/
def pairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun j => (List.range (j + 1)).map fun k => (j, k)

/-- A list of all words in normal form in `m` generators. -/
def forms (m : ℕ) : List (List ℕ) :=
  ((pairs m).sublists.filter fun r => r.Pairwise fun p q => p.1 < q.1 ∧ p.2 < q.2).map
    fun r => r.flatMap fun p => (List.range' p.2 (p.1 + 1 - p.2)).reverse

theorem mem_pairs {m : ℕ} {p : ℕ × ℕ} : p ∈ pairs m ↔ p.2 ≤ p.1 ∧ p.1 < m := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j, hj, k, hk, rfl⟩
    exact ⟨by omega, hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, h2, p.2, by omega, rfl⟩

theorem pairwise_pairs (m : ℕ) :
    (pairs m).Pairwise fun p q => p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2 := by
  rw [pairs, List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, List.pairwise_lt_range.imp fun h => ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => Or.inr ⟨rfl, h⟩
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, -, rfl⟩ _ ⟨l, -, rfl⟩
    exact Or.inl h

/-- The list contains the words in normal form and no others. -/
theorem isNormalForm_iff {m : ℕ} {w : List ℕ} : IsNormalForm m w ↔ w ∈ forms m := by
  simp only [IsNormalForm, forms, List.mem_map, List.mem_filter, List.mem_sublists,
    decide_eq_true_eq]
  constructor
  · rintro ⟨r, h1, h2, rfl⟩
    refine ⟨r, ⟨?_, h2⟩, rfl⟩
    have h3 : r.Pairwise fun p q => p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2 :=
      h2.imp fun h => Or.inl h.1
    have h4 : r.Nodup := h2.imp fun h e => h.1.ne (congrArg Prod.fst e)
    have : Std.Antisymm fun p q : ℕ × ℕ => p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2 :=
      ⟨fun p q h h' => by omega⟩
    exact List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset h4 fun p hp => mem_pairs.2 (h1 p hp)) h3 (pairwise_pairs m)
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    exact ⟨r, fun p hp => mem_pairs.1 (h1.subset hp), h2, rfl⟩

/-- With one generator the words in normal form are `1` and `u₀`, with two generators there are the
further words `u₁`, `u₁ u₀` and `u₀ u₁`. -/
theorem isNormalForm_two (w : List ℕ) :
    (IsNormalForm 1 w ↔ w ∈ ({[], [0]} : Finset (List ℕ))) ∧
      (IsNormalForm 2 w ↔ w ∈ ({[], [0], [1], [1, 0], [0, 1]} : Finset (List ℕ))) := by
  have h1 : (forms 1).toFinset = {[], [0]} := by decide
  have h2 : (forms 2).toFinset = {[], [0], [1], [1, 0], [0, 1]} := by decide
  rw [isNormalForm_iff, isNormalForm_iff, ← h1, ← h2, List.mem_toFinset, List.mem_toFinset]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The number of words in normal form in up to four generators is a Catalan number, the dimension
of the Temperley–Lieb algebra. -/
theorem ncard_isNormalForm {m : ℕ} (hm : m ≤ 4) :
    {w | IsNormalForm m w}.ncard = catalan (m + 1) := by
  have h : {w | IsNormalForm m w} = ((forms m).toFinset : Set (List ℕ)) := by
    ext w
    simp [isNormalForm_iff]
  rw [h, Set.ncard_coe_finset, catalan_eq_centralBinom_div]
  interval_cases m <;> decide +kernel

end Published2.JonesNormalForm.Sanity
