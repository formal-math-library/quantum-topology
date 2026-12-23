import Canon.Lemmas.Links3.Surface.HandleWord
import Canon.Published3.Surface.HandleWord
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests of the loops around consecutive handles

The loop around all handles is the boundary word, the loops around neighbouring blocks of handles
are multiplied, and every loop is homologous to zero. In genus three the loop around the first two
handles is a product of two commutators.
-/

namespace Published3.HandleWordSanity

open commutatorElement

open FreeGroup (of)

/-- The loop around all handles is the boundary word. -/
theorem boundary (g : ℕ) : handleWord g 0 g = FreeGroup.mk (FlatConnection.surfaceWord g) :=
  handleWord_zero_self

/-- The loops around the handles `p, …, q - 1` and `q, …, r - 1` are multiplied in this order. -/
theorem mul (g : ℕ) {p q r : ℕ} (h : p ≤ q) (h' : q ≤ r) :
    handleWord g p q * handleWord g q r = handleWord g p r :=
  handleWord_mul h h'

/-- The first two commutators in genus three. -/
theorem genus_three : handleWord 3 0 2 =
    ⁅of ((0 : Fin 3), (0 : Fin 2)), of (0, 1)⁆ * ⁅of ((1 : Fin 3), (0 : Fin 2)), of (1, 1)⁆ := by
  decide

/-- The loop around the first handle is not trivial. -/
theorem ne_one : handleWord 2 0 1 ≠ 1 := by
  decide

/-- The loops are homologous to zero. -/
theorem abelianization_of (g p q : ℕ) : Abelianization.of (handleWord g p q) = 1 :=
  abelianization_handleWord g p q

end Published3.HandleWordSanity
