/-
Tests of the orbifold Euler characteristic.
-/
import Canon.Lemmas.Surface.EulerPositive
import Canon.Published3.Seifert.OrbifoldEulerCharacteristic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The orbifold Euler characteristic, tested

Without holes and cone points it is the Euler characteristic of the surface.  Cone points of order
one change nothing, and one of infinite order counts as a hole.  The orbifolds with boundary that
are not hyperbolic are the disc with at most one cone point, the disc with two cone points of order
two, the annulus and the Möbius band.
-/

namespace Published3.OrbifoldEulerCharacteristicSanity

open Published3.Seifert

variable {o : Bool} {g n r : ℕ} {α : Fin r → ℕ}

/-- A closed orientable surface of genus `g`. -/
theorem orbifoldEulerChar_orientable (S : Type) [TopologicalSpace S] [T2Space S] (g : ℕ)
    (h : Surface.IsOfType S g 0 0) :
    orbifoldEulerChar true g 0 ![] = AlgebraicTopology.eulerCharacteristic S := by
  have h := Surface.IsOfType.eulerCharacteristic_eq_of_punctured h
  simp [orbifoldEulerChar, h]

/-- A closed surface with `k` crosscaps. -/
theorem orbifoldEulerChar_nonorientable (S : Type) [TopologicalSpace S] [T2Space S] (k : ℕ)
    (h : Surface.IsNonorientableOfGenus S k) :
    orbifoldEulerChar false k 0 ![] = AlgebraicTopology.eulerCharacteristic S := by
  have h := Surface.IsNonorientableOfGenus.eulerCharacteristic_eq h
  simp [orbifoldEulerChar, h]

/-- A cone point of order `1` is an ordinary point, one of order `∞` is a hole. -/
theorem orbifoldEulerChar_snoc :
    orbifoldEulerChar o g n (Fin.snoc α 1 : Fin (r + 1) → ℕ) = orbifoldEulerChar o g n α ∧
      orbifoldEulerChar o g n (Fin.snoc α 0 : Fin (r + 1) → ℕ) =
        orbifoldEulerChar o g (n + 1) α := by
  constructor
  · simp [orbifoldEulerChar, Fin.sum_univ_castSucc]
  · simp only [orbifoldEulerChar, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    push_cast
    ring

/-- The Euler characteristics of the torus, of the Klein bottle and of the spheres with three cone
points of the orders `(2, 3, 5)`, `(3, 3, 3)` and `(2, 3, 7)`. -/
theorem values : orbifoldEulerChar true 1 0 ![] = 0 ∧ orbifoldEulerChar false 2 0 ![] = 0 ∧
    orbifoldEulerChar true 0 0 ![2, 3, 5] = 1 / 30 ∧ orbifoldEulerChar true 0 0 ![3, 3, 3] = 0 ∧
      orbifoldEulerChar true 0 0 ![2, 3, 7] = -1 / 42 := by
  norm_num [orbifoldEulerChar, Fin.sum_univ_succ]

/-- **The orbifolds with boundary that are not hyperbolic**, if all cone points are singular: the
disc with at most one cone point, the disc with two cone points of order two, the annulus and the
Möbius band. -/
theorem not_isHyperbolicOrbifold_iff (hn : 0 < n) (hα : ∀ i, 2 ≤ α i) (hg : o = false → 0 < g) :
    ¬ IsHyperbolicOrbifold o g n α ↔
      o = true ∧ g = 0 ∧ n = 1 ∧ r ≤ 1 ∨ o = true ∧ g = 0 ∧ n = 1 ∧ r = 2 ∧ (∀ i, α i = 2) ∨
        o = true ∧ g = 0 ∧ n = 2 ∧ r = 0 ∨ o = false ∧ g = 1 ∧ n = 1 ∧ r = 0 := by
  have h1 (i) : ((α i : ℚ)⁻¹ - 1) ≤ -1 / 2 := by
    have h : ((α i : ℚ))⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by exact_mod_cast hα i)
    linarith
  have h2 : ∑ i, ((α i : ℚ)⁻¹ - 1) ≤ r * (-1 / 2) := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h1 i
  rw [IsHyperbolicOrbifold, not_lt, orbifoldEulerChar]
  constructor
  · intro h
    cases o
    · have h3 : 2 * g + 2 * n + r ≤ 4 := by
        have h : (2 * g + 2 * n + r : ℚ) ≤ 4 := by
          rw [if_neg Bool.false_ne_true] at h
          linarith
        exact_mod_cast h
      have := hg rfl
      exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
    · have h3 : 4 * g + 2 * n + r ≤ 4 := by
        have h : (4 * g + 2 * n + r : ℚ) ≤ 4 := by
          rw [if_pos rfl, Nat.cast_mul, Nat.cast_two] at h
          linarith
        exact_mod_cast h
      obtain rfl : g = 0 := by omega
      obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      · obtain hr | rfl : r ≤ 1 ∨ r = 2 := by omega
        · exact Or.inl ⟨rfl, rfl, rfl, hr⟩
        · have h4 : ∀ i, (2 : ℚ)⁻¹ ≤ (α i : ℚ)⁻¹ := by
            have h5 := h1 0
            have h6 := h1 1
            rw [Fin.sum_univ_two] at h
            norm_num [Fin.forall_fin_two] at h ⊢
            constructor <;> linarith
          refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, fun i => (hα i).antisymm' ?_⟩)
          exact_mod_cast (inv_le_inv₀ two_pos (Nat.cast_pos.2 (two_pos.trans_le (hα i)))).1 (h4 i)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega⟩))
  · rintro (⟨rfl, rfl, rfl, hr⟩ | ⟨rfl, rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩)
    · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      · norm_num
      · norm_num [Fin.sum_univ_one]
    · norm_num [h]
    · norm_num
    · norm_num

end Published3.OrbifoldEulerCharacteristicSanity
