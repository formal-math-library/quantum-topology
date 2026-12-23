/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Quantum.FredkinGate
import Canon.Published3.Quantum.ReversibleCircuit.Sanity

/-!
# Tests for the Fredkin gate

* The values on three bits (`fredkin_apply_three`): with one input `0` the gate computes the
  conjunction of the control and the other input (`fredkin_and`).
* **Conservative logic**: the gate keeps the number of ones (`card_fredkin`), which the controlled
  NOT does not.
* The gate is the circuit of a controlled NOT, a Toffoli gate and the same controlled NOT
  (`reversibleCircuit_eq_fredkin`).
-/

namespace Published3.Quantum

namespace FredkinGateSanity

open ReversibleCircuitSanity

/-- The values on three bits, the first of them the control. -/
theorem fredkin_apply_three (c a b : Bool) :
    fredkin (0 : Fin 3) 1 2 ![c, a, b] = if c then ![c, b, a] else ![c, a, b] := by
  revert c a b
  decide

/-- With the last input `0` the last output is the conjunction of the other two inputs. -/
theorem fredkin_and (c a : Bool) : fredkin (0 : Fin 3) 1 2 ![c, a, false] 2 = (c && a) := by
  revert c a
  decide

variable {ι : Type*} [DecidableEq ι]

/-- For different wires, the gate exchanges two bits exactly when the control is `1`. -/
theorem fredkin_apply {c a b : ι} (ha : c ≠ a) (hb : c ≠ b) (x : ι → Bool) :
    fredkin c a b x = if x c then x ∘ Equiv.swap a b else x := by
  change (if c ≠ a ∧ c ≠ b ∧ x c = true then _ else _) = _
  simp [ha, hb]

/-- **Conservative logic.**  The gate keeps the number of ones. -/
theorem card_fredkin [Fintype ι] (c a b : ι) (x : ι → Bool) :
    (Finset.univ.filter fun i => fredkin c a b x i = true).card =
      (Finset.univ.filter fun i => x i = true).card := by
  change (Finset.univ.filter fun i =>
    (if c ≠ a ∧ c ≠ b ∧ x c = true then x ∘ Equiv.swap a b else x) i = true).card = _
  split_ifs
  · exact Finset.card_equiv (Equiv.swap a b) fun i => by simp
  · rfl

/-- **The gate as a circuit.**  For three different wires, the gate is a controlled NOT from `b` to
`a`, a Toffoli gate with the controls `c` and `a` and the target `b`, and the same controlled NOT
again. -/
theorem reversibleCircuit_eq_fredkin {c a b : ι} (ha : c ≠ a) (hb : c ≠ b) (hab : a ≠ b) :
    reversibleCircuit [({b}, a), ({c, a}, b), ({b}, a)] = fredkin c a b := by
  refine Equiv.ext fun x => ?_
  change generalizedToffoli {b} a (generalizedToffoli {c, a} b (generalizedToffoli {b} a x)) = _
  rw [fredkin_apply ha hb]
  have h1 : ∀ y : ι → Bool, generalizedToffoli {b} a y = Function.update y a (y a ^^ y b) :=
    fun y => by
      rw [generalizedToffoli_apply, Finset.erase_eq_of_notMem (by simpa using hab)]
      simp
  have h2 : ∀ y : ι → Bool, generalizedToffoli {c, a} b y =
      Function.update y b (y b ^^ (y c && y a)) := fun y => by
    rw [generalizedToffoli_apply, Finset.erase_eq_of_notMem (by simp [hab.symm, hb.symm])]
    simp
  rw [h1, h2, h1]
  funext i
  by_cases hi : i = b
  · subst hi
    cases hc : x c <;> simp [hab, hab.symm, ha, hc, Bool.xor_comm, Bool.xor_left_comm]
  · by_cases hi' : i = a
    · subst hi'
      cases hc : x c <;> simp [hab, hab.symm, ha, hc, Bool.xor_comm, Bool.xor_left_comm]
    · cases hc : x c <;> simp [hi, hi', Equiv.swap_apply_of_ne_of_ne]

end FredkinGateSanity

end Published3.Quantum
