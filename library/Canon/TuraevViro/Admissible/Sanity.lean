/-
Tests for admissible triples of colours.
-/
import Canon.TuraevViro.Admissible
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Canon.Topology.ThreeManifold.TuraevViro.AdmissibleTriple
import Canon.TuraevViro.HalfIntegerAdmissible
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for admissible triples

Examples, failures of each of the three conditions, the number of admissible triples at the level
`4`, symmetry, the form with subtractions, the triples with a zero, and stability under
`(i, j, k) ↦ (r - 2 - i, r - 2 - j, k)`.  Admissible triples are those that come from `x + y + z`
strands joining three bundles in pairs, with `x + y + z ≤ r - 2`.  The admissible triples of integer
colours used with quantum `6j`-symbols and in state sums over cell decompositions are the same
triples, and those of half-integer colours become the same triples when every colour is doubled.
-/

namespace TuraevViro.AdmissibleSanity

/-- The triple `(1, 1, 0)` is admissible at the level `5`. -/
theorem admissible_five : Admissible 5 1 1 0 := by decide

/-- The triple `(1, 1, 0)` is admissible at the level `3`, where `1` is the largest colour and the
sum `2` the largest sum; one of its triangle inequalities is an equality. -/
theorem admissible_three : Admissible 3 1 1 0 := by decide

/-- The triple `(2, 2, 2)` is admissible at the level `5`. -/
theorem admissible_five_two : Admissible 5 2 2 2 := by decide

/-- A triple with an odd sum is not admissible. -/
theorem not_admissible_odd : ¬ Admissible 5 1 1 1 := by decide

/-- A triple that fails one of the three triangle inequalities is not admissible. -/
theorem not_admissible_triangle :
    ¬ Admissible 7 1 1 4 ∧ ¬ Admissible 7 1 4 1 ∧ ¬ Admissible 7 4 1 1 := by
  decide

/-- A triple with sum larger than `2 (r - 2)` is not admissible. -/
theorem not_admissible_sum : ¬ Admissible 4 2 2 2 := by decide

/-- At the level `4` there are ten admissible triples: `(0, 0, 0)` and the three arrangements
of each of `(1, 1, 0)`, `(2, 2, 0)` and `(1, 1, 2)`. -/
theorem card_admissible_four :
    ((Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3).filter
      fun p => Admissible 4 p.1 p.2.1 p.2.2).card = 10 := by
  decide

/-- Admissibility does not depend on the order of the first two colours. -/
theorem admissible_comm (r i j k : ℕ) : Admissible r i j k ↔ Admissible r j i k := by
  unfold Admissible
  rw [show i + j + k = j + i + k by ring]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ <;>
    exact ⟨h2, h1, h3, by omega, by omega, by omega, h7, h8⟩

/-- Admissibility is invariant under cyclic permutation of the colours. -/
theorem admissible_rotate (r i j k : ℕ) : Admissible r i j k ↔ Admissible r j k i := by
  unfold Admissible
  rw [show i + j + k = j + k + i by ring]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact ⟨h2, h3, h1, by omega, by omega, by omega, h7, h8⟩
  · exact ⟨h3, h1, h2, by omega, by omega, by omega, h7, h8⟩

/-- A triple with a colour `0` is admissible exactly when the other two colours are equal and
lie in `{0, …, r - 2}`. -/
theorem admissible_zero_iff (r i j : ℕ) : Admissible r i j 0 ↔ i = j ∧ i + 2 ≤ r := by
  unfold Admissible
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨by omega, h1⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, h, by omega, by omega, by omega, by omega, ⟨i, by ring⟩, by omega⟩

/-- For `r ≥ 2` admissibility reads as in the source: colours at most `r - 2`, the triangle
inequalities, an even sum, and a sum at most `2 (r - 2)`. -/
theorem admissible_iff_sub (r i j k : ℕ) (hr : 2 ≤ r) :
    Admissible r i j k ↔ (i ≤ r - 2 ∧ j ≤ r - 2 ∧ k ≤ r - 2) ∧
      (k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i) ∧ Even (i + j + k) ∧ i + j + k ≤ 2 * (r - 2) := by
  unfold Admissible
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨h4, h5, h6⟩, h7, by omega⟩
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩
    exact ⟨by omega, by omega, by omega, h4, h5, h6, h7, by omega⟩

/-- If `(i, j, k)` is admissible, so is `(r - 2 - i, r - 2 - j, k)` (Lemma A.3 (b) of the
source, first half). -/
theorem admissible_reflect (r i j k : ℕ) (h : Admissible r i j k) :
    Admissible r (r - 2 - i) (r - 2 - j) k := by
  unfold Admissible at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨by omega, by omega, h3, by omega, by omega, by omega, ?_, by omega⟩
  rw [Nat.even_iff] at h7 ⊢
  omega

/-- A triple is admissible at the level `r` exactly when three bundles of `i`, `j` and `k` strands
can be joined in pairs without turning back, by `x`, `y` and `z` strands, with `x + y + z ≤ r - 2`
strands in all. -/
theorem admissible_iff_exists_strands (r i j k : ℕ) :
    Admissible r i j k ↔
      ∃ x y z : ℕ, i = x + y ∧ j = y + z ∧ k = z + x ∧ x + y + z + 2 ≤ r := by
  unfold Admissible
  constructor
  · rintro ⟨-, -, -, h4, h5, h6, ⟨m, hm⟩, h8⟩
    exact ⟨m - j, m - k, m - i, by omega, by omega, by omega, by omega⟩
  · rintro ⟨x, y, z, rfl, rfl, rfl, h⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨x + y + z, by ring⟩,
      by omega⟩

/-- Admissibility is the condition `TuraevViro.IsAdmissibleTriple` on triples of integer colours,
at every level. -/
theorem admissible_iff_isAdmissibleTriple (r i j k : ℕ) :
    Admissible r i j k ↔ IsAdmissibleTriple r i j k := by
  unfold Admissible IsAdmissibleTriple
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Admissibility is the condition `QuantumGroup.IsAdmissibleColorTriple` on the colours of quantum
`6j`-symbols, at every level. -/
theorem admissible_iff_isAdmissibleColorTriple (r i j k : ℕ) :
    Admissible r i j k ↔ QuantumGroup.IsAdmissibleColorTriple r i j k := by
  unfold Admissible QuantumGroup.IsAdmissibleColorTriple QuantumGroup.levelColors
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨by omega, by omega, by omega, h4, h5, h6, h7, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨by omega, by omega, by omega, h4, h5, h6, h7, by omega⟩

/-- The triple `(i, j, k)` of integer colours is admissible exactly when the triple
`(i/2, j/2, k/2)` of half-integer colours is, at every level. -/
theorem admissible_iff_isAdmissibleTriple_div_two (r i j k : ℕ) :
    Admissible r i j k ↔ HalfInteger.IsAdmissibleTriple r (i / 2) (j / 2) (k / 2) := by
  rw [admissible_iff_exists_strands]
  constructor
  · rintro ⟨x, y, z, rfl, rfl, rfl, h⟩
    have hx : (0 : ℚ) ≤ x := Nat.cast_nonneg x
    have hy : (0 : ℚ) ≤ y := Nat.cast_nonneg y
    have hz : (0 : ℚ) ≤ z := Nat.cast_nonneg z
    have hr : (x : ℚ) + y + z + 2 ≤ r := by exact_mod_cast h
    refine ⟨⟨x + y, y + z, z + x, ⟨by omega, by omega, by omega⟩, rfl, rfl, rfl⟩,
      ⟨?_, ?_, ?_⟩, ⟨x + y + z, ?_⟩, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨-, ⟨h4, h5, h6⟩, ⟨s, hs⟩, h8⟩
    have h4' : k ≤ i + j := by exact_mod_cast (by linarith : (k : ℚ) ≤ i + j)
    have h5' : i ≤ j + k := by exact_mod_cast (by linarith : (i : ℚ) ≤ j + k)
    have h6' : j ≤ k + i := by exact_mod_cast (by linarith : (j : ℚ) ≤ k + i)
    have hs' : ((i + j + k : ℕ) : ℤ) = 2 * s := by
      have : (i : ℚ) + j + k = 2 * s := by linarith
      exact_mod_cast this
    have h8' : i + j + k + 4 ≤ 2 * r := by
      exact_mod_cast (by linarith : (i : ℚ) + j + k + 4 ≤ 2 * r)
    exact ⟨s.toNat - j, s.toNat - k, s.toNat - i, by omega, by omega, by omega, by omega⟩

end TuraevViro.AdmissibleSanity
