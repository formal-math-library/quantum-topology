/-
Tests for the weight of a signed sequence with divided powers.
-/
import Canon.QuantumGroup.SignedSequence
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `QuantumGroup.Udot.wtDiv`

* Values for general simple roots: the empty sequence, one letter, `E_i`, `F_i`, `E_i F_i`.
* Properties: additivity under concatenation; a divided power weighs as much as the power it
  divides.
* Examples: `sl₂`, with weights `ℤ` and simple root `2`; `sl₃`, with weights written in
  fundamental coordinates; a case where the exponent matters and one where the sign matters.
-/

namespace QuantumGroup

namespace Udot

section General

variable {I : Type*} {X : Type*} [AddCommGroup X] (α : I → X)

/-- The empty sequence has weight `0`. -/
theorem wtDiv_nil_eq_zero : wtDiv α ([] : List (ℤˣ × I × ℕ)) = 0 := by
  simp [wtDiv]

/-- A letter `(ε, i, a)` in front adds `(a * ε) • α i`. -/
theorem wtDiv_cons_eq (s : ℤˣ × I × ℕ) (w : List (ℤˣ × I × ℕ)) :
    wtDiv α (s :: w) = ((s.2.2 : ℤ) * ((s.1 : ℤˣ) : ℤ)) • α s.2.1 + wtDiv α w := by
  simp [wtDiv]

/-- The weight is additive under concatenation. -/
theorem wtDiv_append_eq_add (u v : List (ℤˣ × I × ℕ)) :
    wtDiv α (u ++ v) = wtDiv α u + wtDiv α v := by
  simp [wtDiv]

/-- `E_i` has weight `α i`. -/
theorem wtDiv_E (i : I) : wtDiv α [((1 : ℤˣ), i, 1)] = α i := by
  simp [wtDiv]

/-- `F_i` has weight `-α i`. -/
theorem wtDiv_F (i : I) : wtDiv α [((-1 : ℤˣ), i, 1)] = -α i := by
  simp [wtDiv]

/-- The divided power `E_i^(a)` has weight `a • α i`. -/
theorem wtDiv_E_divided (i : I) (a : ℕ) : wtDiv α [((1 : ℤˣ), i, a)] = (a : ℤ) • α i := by
  simp [wtDiv]

/-- The divided power `F_i^(a)` has weight `-(a • α i)`. -/
theorem wtDiv_F_divided (i : I) (a : ℕ) : wtDiv α [((-1 : ℤˣ), i, a)] = -((a : ℤ) • α i) := by
  simp [wtDiv]

/-- `E_i F_i` has weight `0`. -/
theorem wtDiv_EF (i : I) : wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = 0 := by
  simp [wtDiv]

/-- A divided power `E_{εi}^(a)` weighs as much as the `a`-fold repetition of the letter. -/
theorem wtDiv_replicate_eq (e : ℤˣ) (i : I) (a : ℕ) :
    wtDiv α (List.replicate a (e, i, 1)) = wtDiv α [(e, i, a)] := by
  induction a with
  | zero => simp [wtDiv]
  | succ a ih =>
    rw [List.replicate_succ, wtDiv_cons_eq, ih]
    simp [wtDiv, add_mul, add_smul, add_comm]

end General

/-- In `sl₂` (weights `ℤ`, simple root `2`): `E^(3) F` has weight `3 * 2 - 2 = 4`. -/
theorem wtDiv_sl2_value :
    wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), 0, 3), ((-1 : ℤˣ), 0, 1)] = 4 := by
  decide

/-- In `sl₂`: `F^(2) E` has weight `-2`. -/
theorem wtDiv_sl2_value_neg :
    wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), 0, 2), ((1 : ℤˣ), 0, 1)] = -2 := by
  decide

/-- The exponent matters: in `sl₂` the divided power `E^(2)` does not have the weight of `E`. -/
theorem wtDiv_sl2_exponent : wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), 0, 2)] ≠ 2 := by
  decide

/-- The sign matters: in `sl₂` the weights of `E` and `F` differ. -/
theorem wtDiv_sl2_sign :
    wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), 0, 1)] ≠
      wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), 0, 1)] := by
  decide

/-- In `sl₃`, with weights in fundamental coordinates and simple roots `(2, -1)` and `(-1, 2)`:
`E_0 E_1^(2) F_0` has weight `2 α_1 = (-2, 4)`. -/
theorem wtDiv_sl3_value :
    wtDiv (![![2, -1], ![-1, 2]] : Fin 2 → Fin 2 → ℤ)
      [((1 : ℤˣ), 0, 1), ((1 : ℤˣ), 1, 2), ((-1 : ℤˣ), 0, 1)] = ![-2, 4] := by
  funext i
  fin_cases i <;> simp [wtDiv]

end Udot

end QuantumGroup
