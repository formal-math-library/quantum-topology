/-
Tests for the labels at the upper ends of a braid.
-/
import Canon.Lemmas.Braid.Perm
import Canon.Published3.Braid.Ends
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the labels at the upper ends of a braid

* The trivial braid keeps the labels, a generator and its inverse exchange two neighbouring ones,
  and the labels of a product, drawn with its first factor below, come from those of its factors in
  turn.
* In the braid `σ₁ σ₂` on three strands the first strand ends on the right: the labels `x, y, z`
  become `y, z, x`.
* All labels stay at their places, whatever they are, exactly when the braid is pure.
-/

namespace Published3.BraidEndsSanity

open Braid

variable {n : ℕ} {X : Type*}

/-- The trivial braid keeps the labels. -/
theorem braidEnds_one (s : Fin n → X) : braidEnds 1 s = s := by
  simp [braidEnds]

/-- The second factor of a product carries the labels that the first one leaves. -/
theorem braidEnds_mul (β γ : BraidGroup n) (s : Fin n → X) :
    braidEnds (β * γ) s = braidEnds γ (braidEnds β s) := by
  simp [braidEnds, Function.comp_assoc]

/-- A generator exchanges the labels of its two strands. -/
theorem braidEnds_σ (i : Fin (n - 1)) (s : Fin n → X) :
    braidEnds (BraidGroup.σ i) s ⟨i, by omega⟩ = s ⟨i + 1, by omega⟩ ∧
      braidEnds (BraidGroup.σ i) s ⟨i + 1, by omega⟩ = s ⟨i, by omega⟩ := by
  simp [braidEnds, BraidGroup.toPerm_σ, BraidGroup.adjSwap]

/-- The inverse of a generator exchanges the labels in the same way. -/
theorem braidEnds_σ_inv (i : Fin (n - 1)) (s : Fin n → X) :
    braidEnds (BraidGroup.σ i)⁻¹ s = braidEnds (BraidGroup.σ i) s := by
  rw [braidEnds, braidEnds, BraidGroup.toPerm_σ_inv, BraidGroup.toPerm_σ]

/-- In the braid `σ₁ σ₂` the first strand crosses the other two and ends on the right. -/
theorem braidEnds_three (x y z : X) :
    braidEnds (BraidGroup.σ 0 * BraidGroup.σ 1 : BraidGroup 3) ![x, y, z] = ![y, z, x] := by
  have h : BraidGroup.toPerm 3 (BraidGroup.σ 0 * BraidGroup.σ 1) =
      Equiv.swap 0 1 * Equiv.swap 1 2 := by
    rw [map_mul, BraidGroup.toPerm_σ, BraidGroup.toPerm_σ]
    rfl
  funext j
  rw [braidEnds, h]
  fin_cases j <;> rfl

/-- A braid keeps all labels at their places, whatever they are, exactly when it is pure: its
permutation is trivial. -/
theorem forall_braidEnds_eq_iff (β : BraidGroup n) :
    (∀ s : Fin n → ℕ, braidEnds β s = s) ↔ BraidGroup.toPerm n β = 1 := by
  refine ⟨fun h => Equiv.ext fun j => Fin.ext (congrFun (h Fin.val) j), fun h s => ?_⟩
  simp [braidEnds, h]

end Published3.BraidEndsSanity
