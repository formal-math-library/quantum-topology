import Canon.Topology.ThreeManifold.TuraevViro.AdmissibleTriple
import Canon.TuraevViro.Admissible
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Tests for admissible triples of integer colours

Triples that are admissible, a failure of each clause, the number of admissible triples at the
levels `3` and `4`, symmetry, the reading with subtractions, the parametrisation by three natural
numbers, and the agreement with the two other renderings of the notion in the library.
-/

namespace TuraevViro.AdmissibleTripleSanity

/-- `(1, 1, 2)` is admissible at the level `4`; the sum bound `4 = 2 (4 - 2)`, the colour bound
`2 = 4 - 2` and the triangle inequality `2 ≤ 1 + 1` are all attained. -/
theorem isAdmissibleTriple_four : IsAdmissibleTriple 4 1 1 2 := by decide

/-- `(1, 1, 0)` is admissible at the smallest level `3` of the source. -/
theorem isAdmissibleTriple_three : IsAdmissibleTriple 3 1 1 0 := by decide

/-- `(2, 2, 2)` is admissible at the level `5`. -/
theorem isAdmissibleTriple_five : IsAdmissibleTriple 5 2 2 2 := by decide

/-- A triple with an odd sum is not admissible, though its colours lie in `{0, …, 3}`, it
satisfies the triangle inequalities and its sum is at most `6`. -/
theorem not_isAdmissibleTriple_odd : ¬ IsAdmissibleTriple 5 1 1 1 := by decide

/-- A triple that fails any one of the three triangle inequalities is not admissible. -/
theorem not_isAdmissibleTriple_triangle :
    ¬ IsAdmissibleTriple 7 1 1 4 ∧ ¬ IsAdmissibleTriple 7 1 4 1 ∧ ¬ IsAdmissibleTriple 7 4 1 1 := by
  decide

/-- `(2, 2, 2)` is not admissible at the level `4`: its colours lie in `{0, 1, 2}`, it satisfies
the triangle inequalities and has an even sum, but `6 > 2 (4 - 2)`. -/
theorem not_isAdmissibleTriple_sum : ¬ IsAdmissibleTriple 4 2 2 2 := by decide

/-- A colour outside `{0, …, r - 2}` is not admitted. -/
theorem not_isAdmissibleTriple_colour : ¬ IsAdmissibleTriple 3 2 2 0 := by decide

/-- At the level `3` there are four admissible triples: `(0, 0, 0)` and the three arrangements of
`(1, 1, 0)`. -/
theorem card_isAdmissibleTriple_three :
    ((Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
      fun p => IsAdmissibleTriple 3 p.1 p.2.1 p.2.2).card = 4 := by
  decide

/-- At the level `4` there are ten admissible triples: `(0, 0, 0)` and the three arrangements of
each of `(1, 1, 0)`, `(2, 2, 0)` and `(1, 1, 2)`. -/
theorem card_isAdmissibleTriple_four :
    ((Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3).filter
      fun p => IsAdmissibleTriple 4 p.1 p.2.1 p.2.2).card = 10 := by
  decide

/-- Admissibility is unchanged when the first two colours are exchanged. -/
theorem isAdmissibleTriple_swap (r i j k : ℕ) :
    IsAdmissibleTriple r i j k ↔ IsAdmissibleTriple r j i k := by
  unfold IsAdmissibleTriple
  rw [show i + j + k = j + i + k by ring]
  constructor <;> rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩ <;>
    exact ⟨⟨h2, h1, h3⟩, ⟨by omega, by omega, by omega⟩, h7, h8⟩

/-- Admissibility is unchanged under a cyclic permutation of the colours. -/
theorem isAdmissibleTriple_rotate (r i j k : ℕ) :
    IsAdmissibleTriple r i j k ↔ IsAdmissibleTriple r j k i := by
  unfold IsAdmissibleTriple
  rw [show i + j + k = j + k + i by ring]
  constructor <;> rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩
  · exact ⟨⟨h2, h3, h1⟩, ⟨by omega, by omega, by omega⟩, h7, h8⟩
  · exact ⟨⟨h3, h1, h2⟩, ⟨by omega, by omega, by omega⟩, h7, h8⟩

/-- A triple with first colour `0` is admissible exactly when the other two colours are one and
the same colour of `{0, …, r - 2}`. -/
theorem isAdmissibleTriple_zero_iff (r i j : ℕ) :
    IsAdmissibleTriple r 0 i j ↔ i = j ∧ i + 2 ≤ r := by
  unfold IsAdmissibleTriple
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨by omega, h, h⟩, ⟨by omega, by omega, by omega⟩, ⟨i, by ring⟩, by omega⟩

/-- For `r ≥ 2`, and so for the levels `r ≥ 3` of the source, admissibility reads as printed:
colours at most `r - 2`, the three triangle inequalities, an even sum, and a sum at most
`2 (r - 2)`. -/
theorem isAdmissibleTriple_iff_sub (r i j k : ℕ) (hr : 2 ≤ r) :
    IsAdmissibleTriple r i j k ↔ (i ≤ r - 2 ∧ j ≤ r - 2 ∧ k ≤ r - 2) ∧
      (k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i) ∧ Even (i + j + k) ∧ i + j + k ≤ 2 * (r - 2) := by
  unfold IsAdmissibleTriple
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h7, h8⟩
    exact ⟨⟨by omega, by omega, by omega⟩, h4, h7, by omega⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h7, h8⟩
    exact ⟨⟨by omega, by omega, by omega⟩, h4, h7, by omega⟩

/-- The admissible triples at the level `r` are the triples `(x + y, y + z, z + x)` with `x`, `y`,
`z` natural numbers of sum at most `r - 2`. -/
theorem isAdmissibleTriple_iff_exists (r i j k : ℕ) :
    IsAdmissibleTriple r i j k ↔
      ∃ x y z : ℕ, i = x + y ∧ j = y + z ∧ k = z + x ∧ x + y + z + 2 ≤ r := by
  unfold IsAdmissibleTriple
  constructor
  · rintro ⟨-, ⟨h4, h5, h6⟩, ⟨m, hm⟩, h8⟩
    exact ⟨m - j, m - k, m - i, by omega, by omega, by omega, by omega⟩
  · rintro ⟨x, y, z, rfl, rfl, rfl, h⟩
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      ⟨x + y + z, by ring⟩, by omega⟩

/-- The triangle inequalities and the bound on the sum force every colour into `{0, …, r - 2}`,
so the clause on the colours may be left out. -/
theorem isAdmissibleTriple_iff_of_triangle (r i j k : ℕ) :
    IsAdmissibleTriple r i j k ↔
      (k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i) ∧ Even (i + j + k) ∧ i + j + k + 4 ≤ 2 * r := by
  unfold IsAdmissibleTriple
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨⟨h4, h5, h6⟩, h7, h8⟩
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨h4, h5, h6⟩, h7, h8⟩

/-- If `(i, j, k)` is admissible at the level `r`, so is `(r - 2 - i, r - 2 - j, k)`. -/
theorem isAdmissibleTriple_reflect (r i j k : ℕ) (h : IsAdmissibleTriple r i j k) :
    IsAdmissibleTriple r (r - 2 - i) (r - 2 - j) k := by
  unfold IsAdmissibleTriple at h ⊢
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩ := h
  refine ⟨⟨by omega, by omega, h3⟩, ⟨by omega, by omega, by omega⟩, ?_, by omega⟩
  rw [Nat.even_iff] at h7 ⊢
  omega

/-- `IsAdmissibleTriple` agrees with `TuraevViro.Admissible`, at every level. -/
theorem isAdmissibleTriple_iff_admissible (r i j k : ℕ) :
    IsAdmissibleTriple r i j k ↔ Admissible r i j k := by
  unfold IsAdmissibleTriple Admissible
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩

/-- `IsAdmissibleTriple` agrees with `QuantumGroup.IsAdmissibleColorTriple`, at every level. -/
theorem isAdmissibleTriple_iff_isAdmissibleColorTriple (r i j k : ℕ) :
    IsAdmissibleTriple r i j k ↔ QuantumGroup.IsAdmissibleColorTriple r i j k := by
  unfold IsAdmissibleTriple QuantumGroup.IsAdmissibleColorTriple QuantumGroup.levelColors
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩
    exact ⟨by omega, by omega, by omega, h4, h5, h6, h7, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨h4, h5, h6⟩, h7, by omega⟩

end TuraevViro.AdmissibleTripleSanity
