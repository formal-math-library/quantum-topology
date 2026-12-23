/-
Tests of the six triples of orders.
-/
import Canon.Published3.Seifert.NonDihedralTriples
import Canon.Published3.Seifert.OrbifoldEulerCharacteristic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The six triples, tested

They are the triples of orders, at least two, for which the sphere with these cone points is not
hyperbolic, other than the triples `(2, 2, n)`.
-/

namespace Published3.Seifert.NonDihedralTriplesSanity

/-- A triple of orders `2 ≤ a ≤ b ≤ c` is one of the six triples exactly when the sphere with these
cone points is not hyperbolic and the triple is not `(2, 2, c)`. -/
theorem mem_nonDihedralTriples_iff (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ({a, b, c} : Multiset ℕ) ∈ nonDihedralTriples ↔
      ¬ IsHyperbolicOrbifold true 0 0 ![a, b, c] ∧ b ≠ 2 := by
  have ha0 : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb0 : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  have hc0 : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
  have key : ¬ IsHyperbolicOrbifold true 0 0 ![a, b, c] ↔
      a * b * c ≤ b * c + a * c + a * b := by
    have h : orbifoldEulerChar true 0 0 ![a, b, c] =
        ((b * c + a * c + a * b : ℕ) - (a * b * c : ℕ) : ℚ) / (a * b * c) := by
      simp only [orbifoldEulerChar, Fin.sum_univ_succ]
      push_cast
      simp
      field_simp
      ring
    rw [IsHyperbolicOrbifold, not_lt, h, le_div_iff₀ (by positivity), zero_mul, sub_nonneg,
      Nat.cast_le]
  rw [key]
  have hfin : ∀ a b c : Fin 7, 2 ≤ a.1 → a.1 ≤ b.1 → b.1 ≤ c.1 →
      (({a.1, b.1, c.1} : Multiset ℕ) ∈ nonDihedralTriples ↔
        a.1 * b * c ≤ b * c + a * c + a * b ∧ b.1 ≠ 2) := by
    decide +kernel
  have hc : c < 7 → (({a, b, c} : Multiset ℕ) ∈ nonDihedralTriples ↔
      a * b * c ≤ b * c + a * c + a * b ∧ b ≠ 2) := fun hc =>
    hfin ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hc⟩ ha hab hbc
  constructor
  · intro h
    have h6 : ∀ s ∈ nonDihedralTriples, ∀ x ∈ s, x < 7 := by decide +kernel
    exact (hc (h6 _ h c (by simp))).1 h
  · rintro ⟨h, hb⟩
    refine (hc ?_).2 ⟨h, hb⟩
    have hb : 3 ≤ b := by omega
    by_contra h7
    have h7 : 7 ≤ c := by omega
    nlinarith [Nat.mul_le_mul ha hb, Nat.mul_le_mul hb h7, Nat.mul_le_mul ha h7]

/-- The symmetry group of the dodecahedron has rotations of the orders two, three and five. -/
theorem dodecahedral_mem : ({2, 3, 5} : Multiset ℕ) ∈ nonDihedralTriples := by
  decide

/-- The triple `(2, 3, 7)` belongs to a hyperbolic orbifold. -/
theorem hyperbolic_notMem : ({2, 3, 7} : Multiset ℕ) ∉ nonDihedralTriples := by
  decide

end Published3.Seifert.NonDihedralTriplesSanity
