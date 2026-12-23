/-
Tests of the admissible triples and 6-tuples of half-integer colours.
-/
import Canon.TuraevViro.HalfIntegerAdmissible
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Canon.TuraevViro.Admissible
import Canon.Topology.ThreeManifold.TuraevViro.AdmissibleTriple
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests of the admissible triples and 6-tuples of half-integer colours

Admissible and non-admissible triples and 6-tuples at the levels `3` and `5`, one for every
condition; the admissible triples at the level `3`; the triples `(a, a, a)` and `(0, b, b)` and the
6-tuples `(a, a, b, a, b, b)` of the source; the symmetries; that the bound on the colours follows
from the other conditions while their half-integrality does not; and the passage to the integer
colours `0, …, r - 2`, twice the half-integer ones, where the admissible triples become those of
`TuraevViro.Admissible` and of `TuraevViro.IsAdmissibleTriple`.  Without the bound on the sum they
are the admissible triples of spins, `QuantumGroup.IsAdmissibleSpinTriple`.
-/

namespace TuraevViro.HalfInteger.AdmissibleSanity

/-! ### Triples -/

/-- In terms of the doubled colours: the triple `(a/2, b/2, c/2)` is admissible at the level `r`
exactly when `a, b, c ≤ r - 2`, the triangle inequalities hold, and `a + b + c` is even and at
most `2 (r - 2)`. -/
theorem isAdmissibleTriple_div_two_iff (r a b c : ℕ) :
    IsAdmissibleTriple r (a / 2) (b / 2) (c / 2) ↔
      (a + 2 ≤ r ∧ b + 2 ≤ r ∧ c + 2 ≤ r) ∧ (c ≤ a + b ∧ a ≤ b + c ∧ b ≤ c + a) ∧
        Even (a + b + c) ∧ a + b + c + 4 ≤ 2 * r := by
  constructor
  · rintro ⟨⟨a', b', c', hr, ha, hb, hc⟩, ⟨h1, h2, h3⟩, ⟨s, hs⟩, hsum⟩
    have ha' : a = a' := by
      have : (a : ℚ) = a' := by linarith
      exact_mod_cast this
    have hb' : b = b' := by
      have : (b : ℚ) = b' := by linarith
      exact_mod_cast this
    have hc' : c = c' := by
      have : (c : ℚ) = c' := by linarith
      exact_mod_cast this
    subst ha' hb' hc'
    refine ⟨hr, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · have : (c : ℚ) ≤ a + b := by linarith
      exact_mod_cast this
    · have : (a : ℚ) ≤ b + c := by linarith
      exact_mod_cast this
    · have : (b : ℚ) ≤ c + a := by linarith
      exact_mod_cast this
    · have h : ((a + b + c : ℕ) : ℤ) = 2 * s := by
        have : ((a : ℚ) + b + c) = 2 * s := by linarith
        exact_mod_cast this
      have hs0 : 0 ≤ s := by omega
      exact ⟨s.toNat, by omega⟩
    · have : ((a : ℚ) + b + c + 4) ≤ 2 * r := by linarith
      exact_mod_cast this
  · rintro ⟨hr, ⟨h1, h2, h3⟩, ⟨s, hs⟩, hsum⟩
    have h1' : (c : ℚ) ≤ a + b := by exact_mod_cast h1
    have h2' : (a : ℚ) ≤ b + c := by exact_mod_cast h2
    have h3' : (b : ℚ) ≤ c + a := by exact_mod_cast h3
    have hs' : ((a : ℚ) + b + c) = s + s := by exact_mod_cast hs
    have hsum' : ((a : ℚ) + b + c + 4) ≤ 2 * r := by exact_mod_cast hsum
    refine ⟨⟨a, b, c, hr, rfl, rfl, rfl⟩, ⟨by linarith, by linarith, by linarith⟩, ⟨s, ?_⟩,
      by linarith⟩
    push_cast
    linarith

/-- Link with the integer colours. A triple of natural numbers is admissible at the level `r` in
the convention with the colours `0, …, r - 2` (`TuraevViro.Admissible`) exactly when the triple of
its halves is admissible here. -/
theorem isAdmissibleTriple_div_two_iff_admissible (r a b c : ℕ) :
    IsAdmissibleTriple r (a / 2) (b / 2) (c / 2) ↔ TuraevViro.Admissible r a b c := by
  rw [isAdmissibleTriple_div_two_iff]
  unfold TuraevViro.Admissible
  tauto

/-- Link with the admissible triples of integer colours `TuraevViro.IsAdmissibleTriple`: the
triple of the halves of an admissible triple of integer colours is admissible here, and
conversely. -/
theorem isAdmissibleTriple_div_two_iff_isAdmissibleTriple (r a b c : ℕ) :
    IsAdmissibleTriple r (a / 2) (b / 2) (c / 2) ↔ TuraevViro.IsAdmissibleTriple r a b c := by
  rw [isAdmissibleTriple_div_two_iff]
  rfl

/-- Every admissible triple consists of the halves of an admissible triple of integer colours. -/
theorem isAdmissibleTriple_iff_exists (r : ℕ) (i j k : ℚ) :
    IsAdmissibleTriple r i j k ↔
      ∃ a b c : ℕ, i = a / 2 ∧ j = b / 2 ∧ k = c / 2 ∧ TuraevViro.Admissible r a b c := by
  constructor
  · intro h
    obtain ⟨⟨a, b, c, -, rfl, rfl, rfl⟩, -⟩ := id h
    exact ⟨a, b, c, rfl, rfl, rfl, (isAdmissibleTriple_div_two_iff_admissible r a b c).1 h⟩
  · rintro ⟨a, b, c, rfl, rfl, rfl, h⟩
    exact (isAdmissibleTriple_div_two_iff_admissible r a b c).2 h

/-- Examples. At the level `5` the triples `(1/2, 1/2, 1)`, `(1, 1, 1)` and `(3/2, 3/2, 0)` are
admissible. -/
theorem isAdmissibleTriple_five :
    IsAdmissibleTriple 5 (1 / 2) (1 / 2) 1 ∧ IsAdmissibleTriple 5 1 1 1 ∧
      IsAdmissibleTriple 5 (3 / 2) (3 / 2) 0 := by
  refine ⟨⟨⟨1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
      ⟨2, by norm_num⟩, by norm_num⟩,
    ⟨⟨2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
      ⟨3, by norm_num⟩, by norm_num⟩,
    ⟨⟨3, 3, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
      ⟨3, by norm_num⟩, by norm_num⟩⟩

/-- Non-example: the sum `3/2` of `(1/2, 1/2, 1/2)` is not an integer. -/
theorem not_isAdmissibleTriple_half_half_half : ¬ IsAdmissibleTriple 5 (1 / 2) (1 / 2) (1 / 2) := by
  rintro ⟨-, -, ⟨s, hs⟩, -⟩
  have h : (3 : ℤ) = 2 * s := by
    have : (3 : ℚ) = 2 * s := by linarith
    exact_mod_cast this
  omega

/-- Non-example: `(0, 1/2, 3/2)` violates the triangle inequality `k ≤ i + j`, although its sum
`2` is an integer not exceeding `5 - 2`. -/
theorem not_isAdmissibleTriple_zero_half_three_halves :
    ¬ IsAdmissibleTriple 5 0 (1 / 2) (3 / 2) := by
  rintro ⟨-, ⟨h, -, -⟩, -, -⟩
  norm_num at h

/-- Non-example: the sum `4` of `(3/2, 3/2, 1)` exceeds `5 - 2`, although the three colours lie in
`I_5`, satisfy the triangle inequalities and have an integer sum; at the level `6` the triple is
admissible. -/
theorem not_isAdmissibleTriple_three_halves_three_halves_one :
    ¬ IsAdmissibleTriple 5 (3 / 2) (3 / 2) 1 ∧ IsAdmissibleTriple 6 (3 / 2) (3 / 2) 1 := by
  refine ⟨?_, ⟨3, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
    ⟨4, by norm_num⟩, by norm_num⟩
  rintro ⟨-, -, -, h⟩
  norm_num at h

/-- Non-example: `(1/3, 1/3, 1/3)` satisfies the triangle inequalities and has the integer sum
`1 ≤ 5 - 2`, but its entries are not half-integers, so they are not colours. -/
theorem not_isAdmissibleTriple_third : ¬ IsAdmissibleTriple 5 (1 / 3) (1 / 3) (1 / 3) := by
  rintro ⟨⟨a, -, -, -, ha, -, -⟩, -⟩
  have h : (2 : ℤ) = 3 * a := by
    have : (2 : ℚ) = 3 * a := by linarith
    exact_mod_cast this
  omega

/-- Value. At the level `3`, where the colours are `0` and `1/2`, the admissible triples are
`(0, 0, 0)`, `(1/2, 1/2, 0)`, `(1/2, 0, 1/2)` and `(0, 1/2, 1/2)`. -/
theorem isAdmissibleTriple_three_iff (i j k : ℚ) :
    IsAdmissibleTriple 3 i j k ↔
      (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 / 2 ∧ j = 1 / 2 ∧ k = 0) ∨
        (i = 1 / 2 ∧ j = 0 ∧ k = 1 / 2) ∨ (i = 0 ∧ j = 1 / 2 ∧ k = 1 / 2) := by
  constructor
  · intro h
    obtain ⟨⟨a, b, c, -, rfl, rfl, rfl⟩, -⟩ := id h
    obtain ⟨⟨ha, hb, hc⟩, -, ⟨s, hs⟩, -⟩ := (isAdmissibleTriple_div_two_iff 3 a b c).1 h
    have ha' : a = 0 ∨ a = 1 := by omega
    have hb' : b = 0 ∨ b = 1 := by omega
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
      first
        | (exfalso; omega)
        | norm_num
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨⟨0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
        ⟨0, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
        ⟨1, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
        ⟨1, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
        ⟨1, by norm_num⟩, by norm_num⟩

/-- Example of the source. For a colour `a = n/2` of level `r`, the triple `(a, a, a)` is
admissible exactly when `a` is an integer and `a ≤ (r - 2) / 3`. -/
theorem isAdmissibleTriple_diagonal_iff (r n : ℕ) (hn : n + 2 ≤ r) :
    IsAdmissibleTriple r (n / 2) (n / 2) (n / 2) ↔
      (∃ m : ℕ, (n : ℚ) / 2 = m) ∧ (n : ℚ) / 2 ≤ (r - 2) / 3 := by
  rw [isAdmissibleTriple_div_two_iff]
  constructor
  · rintro ⟨-, -, ⟨s, hs⟩, hsum⟩
    refine ⟨⟨n / 2, ?_⟩, ?_⟩
    · have h2 : n = 2 * (n / 2) := by omega
      have h2' : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) := by exact_mod_cast h2
      linarith
    · have : ((n : ℚ) + n + n + 4) ≤ 2 * r := by exact_mod_cast hsum
      linarith
  · rintro ⟨⟨m, hm⟩, hle⟩
    have hm' : n = 2 * m := by
      have : (n : ℚ) = 2 * m := by linarith
      exact_mod_cast this
    have hle' : 3 * n + 4 ≤ 2 * r := by
      have : (3 * (n : ℚ) + 4) ≤ 2 * r := by linarith
      exact_mod_cast this
    exact ⟨⟨hn, hn, hn⟩, ⟨by omega, by omega, by omega⟩, ⟨3 * m, by omega⟩, by omega⟩

/-- Example of the source. For every colour `b = n/2` of level `r` the triple `(0, b, b)` is
admissible. -/
theorem isAdmissibleTriple_zero_self_self (r n : ℕ) (hn : n + 2 ≤ r) :
    IsAdmissibleTriple r 0 (n / 2) (n / 2) := by
  have h := (isAdmissibleTriple_div_two_iff r 0 n n).2
    ⟨⟨by omega, hn, hn⟩, ⟨by omega, by omega, by omega⟩, ⟨n, by omega⟩, by omega⟩
  simpa using h

/-- A triple whose first entry is `0` is admissible exactly when its two other entries are one
colour of the level. -/
theorem isAdmissibleTriple_zero_iff (r : ℕ) (j k : ℚ) :
    IsAdmissibleTriple r 0 j k ↔ j = k ∧ ∃ n : ℕ, n + 2 ≤ r ∧ j = n / 2 := by
  constructor
  · rintro ⟨⟨a, b, c, ⟨-, hb, -⟩, -, rfl, rfl⟩, ⟨h1, h2, h3⟩, -, -⟩
    exact ⟨by linarith, b, hb, rfl⟩
  · rintro ⟨rfl, n, hn, rfl⟩
    exact isAdmissibleTriple_zero_self_self r n hn

/-- Admissibility does not depend on the order of the triple: exchanging the first two entries. -/
theorem isAdmissibleTriple_swap (r : ℕ) (i j k : ℚ) :
    IsAdmissibleTriple r i j k ↔ IsAdmissibleTriple r j i k := by
  have key : ∀ i j k : ℚ, IsAdmissibleTriple r i j k → IsAdmissibleTriple r j i k := by
    rintro i j k ⟨⟨a, b, c, ⟨ha, hb, hc⟩, hi, hj, hk⟩, ⟨h1, h2, h3⟩, ⟨s, hs⟩, hsum⟩
    exact ⟨⟨b, a, c, ⟨hb, ha, hc⟩, hj, hi, hk⟩, ⟨by linarith, by linarith, by linarith⟩,
      ⟨s, by linarith⟩, by linarith⟩
  exact ⟨key i j k, key j i k⟩

/-- Admissibility does not depend on the order of the triple: cyclic rotation. -/
theorem isAdmissibleTriple_rotate (r : ℕ) (i j k : ℚ) :
    IsAdmissibleTriple r i j k ↔ IsAdmissibleTriple r j k i := by
  have key : ∀ i j k : ℚ, IsAdmissibleTriple r i j k → IsAdmissibleTriple r j k i := by
    rintro i j k ⟨⟨a, b, c, ⟨ha, hb, hc⟩, hi, hj, hk⟩, ⟨h1, h2, h3⟩, ⟨s, hs⟩, hsum⟩
    exact ⟨⟨b, c, a, ⟨hb, hc, ha⟩, hj, hk, hi⟩, ⟨by linarith, by linarith, by linarith⟩,
      ⟨s, by linarith⟩, by linarith⟩
  exact ⟨key i j k, fun h => key k i j (key j k i h)⟩

/-- Admissibility does not depend on the order of the triple: exchanging the last two entries. -/
theorem isAdmissibleTriple_swap_right (r : ℕ) (i j k : ℚ) :
    IsAdmissibleTriple r i j k ↔ IsAdmissibleTriple r i k j := by
  have key : ∀ i j k : ℚ, IsAdmissibleTriple r i j k → IsAdmissibleTriple r i k j := by
    rintro i j k ⟨⟨a, b, c, ⟨ha, hb, hc⟩, hi, hj, hk⟩, ⟨h1, h2, h3⟩, ⟨s, hs⟩, hsum⟩
    exact ⟨⟨a, c, b, ⟨ha, hc, hb⟩, hi, hk, hj⟩, ⟨by linarith, by linarith, by linarith⟩,
      ⟨s, by linarith⟩, by linarith⟩
  exact ⟨key i j k, key i k j⟩

/-- The bound on the colours follows from the other conditions, while their half-integrality does
not: a triple of halves of natural numbers that satisfies the triangle inequalities and has an
integer sum at most `r - 2` is admissible at the level `r`. -/
theorem isAdmissibleTriple_of_triangle (r a b c : ℕ)
    (h : (c : ℚ) / 2 ≤ a / 2 + b / 2 ∧ (a : ℚ) / 2 ≤ b / 2 + c / 2 ∧ (b : ℚ) / 2 ≤ c / 2 + a / 2)
    (hs : ∃ s : ℤ, (a : ℚ) / 2 + b / 2 + c / 2 = s) (hsum : (a : ℚ) / 2 + b / 2 + c / 2 ≤ r - 2) :
    IsAdmissibleTriple r (a / 2) (b / 2) (c / 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : (c : ℚ) ≤ a + b := by linarith
  have e2 : (a : ℚ) ≤ b + c := by linarith
  have e3 : (b : ℚ) ≤ c + a := by linarith
  have e4 : ((a : ℚ) + b + c + 4) ≤ 2 * r := by linarith
  have f1 : c ≤ a + b := by exact_mod_cast e1
  have f2 : a ≤ b + c := by exact_mod_cast e2
  have f3 : b ≤ c + a := by exact_mod_cast e3
  have f4 : a + b + c + 4 ≤ 2 * r := by exact_mod_cast e4
  exact ⟨⟨a, b, c, ⟨by omega, by omega, by omega⟩, rfl, rfl, rfl⟩, ⟨h1, h2, h3⟩, hs, hsum⟩

/-- Link with the triples of spins without a level, `QuantumGroup.IsAdmissibleSpinTriple`: the level
only bounds the sum. -/
theorem isAdmissibleTriple_iff_isAdmissibleSpinTriple (r : ℕ) (i j k : ℚ) :
    IsAdmissibleTriple r i j k ↔
      QuantumGroup.IsAdmissibleSpinTriple i j k ∧ i + j + k ≤ r - 2 := by
  refine ⟨fun ⟨⟨a, b, c, _, ha, hb, hc⟩, ⟨h1, h2, h3⟩, ⟨s, hs⟩, hr⟩ =>
    ⟨⟨⟨a, b, c, by linarith, by linarith, by linarith⟩, h1, by linarith, h2, s.toNat, ?_⟩, hr⟩,
    fun ⟨⟨⟨a, b, c, ha, hb, hc⟩, h1, h2, h3, n, hn⟩, hr⟩ => ?_⟩
  · have h0 : (0 : ℚ) ≤ s := by
      rw [← hs, ha, hb, hc]
      positivity
    rw [hs]
    exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast h0)).symm
  · obtain ⟨rfl, rfl, rfl⟩ : i = a / 2 ∧ j = b / 2 ∧ k = c / 2 :=
      ⟨by linarith, by linarith, by linarith⟩
    exact isAdmissibleTriple_of_triangle r a b c ⟨h1, h3, by linarith⟩ ⟨n, by exact_mod_cast hn⟩ hr

/-- Below the levels of the source: at the level `2` the only admissible triple is `(0, 0, 0)`,
and at the levels `0` and `1` there is none. -/
theorem isAdmissibleTriple_small (i j k : ℚ) :
    (IsAdmissibleTriple 2 i j k ↔ i = 0 ∧ j = 0 ∧ k = 0) ∧ ¬ IsAdmissibleTriple 1 i j k ∧
      ¬ IsAdmissibleTriple 0 i j k := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨a, b, c, ⟨ha, hb, hc⟩, rfl, rfl, rfl⟩, -⟩
    have ha' : a = 0 := by omega
    have hb' : b = 0 := by omega
    have hc' : c = 0 := by omega
    subst ha' hb' hc'
    norm_num
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨⟨0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
      ⟨0, by norm_num⟩, by norm_num⟩
  · rintro ⟨⟨a, b, c, ⟨ha, -, -⟩, -⟩, -⟩
    omega
  · rintro ⟨⟨a, b, c, ⟨ha, -, -⟩, -⟩, -⟩
    omega

/-! ### 6-tuples -/

/-- Example. At the level `3` the 6-tuple `(1/2, 0, 1/2, 0, 1/2, 0)` is admissible: its four
triples are `(1/2, 0, 1/2)`, `(0, 0, 0)`, `(1/2, 1/2, 0)` and `(1/2, 0, 1/2)`. -/
theorem isAdmissibleSixTuple_three : IsAdmissibleSixTuple 3 (1 / 2) 0 (1 / 2) 0 (1 / 2) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [isAdmissibleTriple_three_iff] <;> norm_num

/-- Example. At the level `5` the 6-tuple `(1, 1, 1, 1, 1, 1)` is admissible, and at the level `4`
it is not: the sum `3` of its triples exceeds `4 - 2`. -/
theorem isAdmissibleSixTuple_ones :
    IsAdmissibleSixTuple 5 1 1 1 1 1 1 ∧ ¬ IsAdmissibleSixTuple 4 1 1 1 1 1 1 := by
  refine ⟨⟨isAdmissibleTriple_five.2.1, isAdmissibleTriple_five.2.1, isAdmissibleTriple_five.2.1,
    isAdmissibleTriple_five.2.1⟩, ?_⟩
  rintro ⟨⟨-, -, -, h⟩, -⟩
  norm_num at h

/-- Non-example. At the level `5` the 6-tuple `(1/2, 1/2, 0, 0, 1, 1/2)` is not admissible: its
first three triples `(1/2, 1/2, 0)`, `(1/2, 0, 1/2)` and `(1/2, 1, 1/2)` are admissible, but the
fourth triple `(0, 0, 1)` violates a triangle inequality. -/
theorem not_isAdmissibleSixTuple_five :
    ¬ IsAdmissibleSixTuple 5 (1 / 2) (1 / 2) 0 0 1 (1 / 2) ∧
      IsAdmissibleTriple 5 (1 / 2) (1 / 2) 0 ∧ IsAdmissibleTriple 5 (1 / 2) 0 (1 / 2) ∧
        IsAdmissibleTriple 5 (1 / 2) 1 (1 / 2) := by
  refine ⟨?_, ⟨⟨1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
      ⟨1, by norm_num⟩, by norm_num⟩,
    ⟨⟨1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
      ⟨1, by norm_num⟩, by norm_num⟩,
    ⟨⟨1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
      ⟨2, by norm_num⟩, by norm_num⟩⟩
  rintro ⟨-, -, -, -, ⟨h, -, -⟩, -, -⟩
  norm_num at h

/-- Example of the source. The 6-tuple `(a, a, b, a, b, b)` of the colours of the ideal
triangulation of the complement of the figure-eight knot is admissible exactly when the triples
`(a, a, b)` and `(b, b, a)` are. -/
theorem isAdmissibleSixTuple_figureEight_iff (r : ℕ) (a b : ℚ) :
    IsAdmissibleSixTuple r a a b a b b ↔ IsAdmissibleTriple r a a b ∧ IsAdmissibleTriple r b b a := by
  unfold IsAdmissibleSixTuple
  rw [isAdmissibleTriple_rotate r a b b, isAdmissibleTriple_rotate r b a b,
    isAdmissibleTriple_rotate r a b b]
  tauto

/-- The six entries of an admissible 6-tuple are colours of the level: each is `a / 2` for a
natural number `a ≤ r - 2`. -/
theorem exists_of_isAdmissibleSixTuple {r : ℕ} {i j k l m n : ℚ}
    (h : IsAdmissibleSixTuple r i j k l m n) :
    ∀ x ∈ [i, j, k, l, m, n], ∃ a : ℕ, a + 2 ≤ r ∧ x = a / 2 := by
  obtain ⟨⟨⟨a, b, c, ⟨ha, hb, hc⟩, hi, hj, hk⟩, -⟩, ⟨⟨b', d, f, ⟨-, hd, hf⟩, -, hl, hn⟩, -⟩,
    ⟨⟨a', e, f', ⟨-, he, -⟩, -, hm, -⟩, -⟩, -⟩ := h
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨a, ha, hi⟩, ⟨b, hb, hj⟩, ⟨c, hc, hk⟩, ⟨d, hd, hl⟩, ⟨e, he, hm⟩, ⟨f, hf, hn⟩]

/-- A symmetry of the tetrahedron: exchanging `i` with `j` and `l` with `m` permutes the four
triples of a 6-tuple. -/
theorem isAdmissibleSixTuple_swap (r : ℕ) (i j k l m n : ℚ) :
    IsAdmissibleSixTuple r i j k l m n ↔ IsAdmissibleSixTuple r j i k m l n := by
  unfold IsAdmissibleSixTuple
  rw [isAdmissibleTriple_swap r j i k, isAdmissibleTriple_swap_right r k m l]
  tauto

/-- With `n = 0` a 6-tuple is admissible exactly when `l = j`, `m = i` and `(i, j, k)` is an
admissible triple: the tetrahedron degenerates to a triangle. -/
theorem isAdmissibleSixTuple_zero_iff (r : ℕ) (i j k l m : ℚ) :
    IsAdmissibleSixTuple r i j k l m 0 ↔ l = j ∧ m = i ∧ IsAdmissibleTriple r i j k := by
  constructor
  · rintro ⟨h1, ⟨-, ⟨h2, h3, h4⟩, -, -⟩, ⟨-, ⟨h5, h6, h7⟩, -, -⟩, -⟩
    exact ⟨by linarith, by linarith, h1⟩
  · rintro ⟨rfl, rfl, h⟩
    obtain ⟨⟨a, b, c, ⟨ha, hb, hc⟩, rfl, rfl, rfl⟩, -⟩ := id h
    refine ⟨h, ?_, ?_, ?_⟩
    · exact (isAdmissibleTriple_rotate r 0 _ _).1 (isAdmissibleTriple_zero_self_self r b hb)
    · exact (isAdmissibleTriple_rotate r 0 _ _).1 (isAdmissibleTriple_zero_self_self r a ha)
    · exact (isAdmissibleTriple_rotate r _ _ _).1
        ((isAdmissibleTriple_rotate r _ _ _).1 ((isAdmissibleTriple_swap r _ _ _).1 h))

/-- Link with the integer colours. A 6-tuple of halves of natural numbers is admissible exactly
when the four corresponding triples of integer colours are admissible in the sense of
`TuraevViro.Admissible`. -/
theorem isAdmissibleSixTuple_div_two_iff (r a b c d e f : ℕ) :
    IsAdmissibleSixTuple r (a / 2) (b / 2) (c / 2) (d / 2) (e / 2) (f / 2) ↔
      TuraevViro.Admissible r a b c ∧ TuraevViro.Admissible r b d f ∧
        TuraevViro.Admissible r a e f ∧ TuraevViro.Admissible r c d e := by
  unfold IsAdmissibleSixTuple
  simp only [isAdmissibleTriple_div_two_iff_admissible]

end TuraevViro.HalfInteger.AdmissibleSanity
