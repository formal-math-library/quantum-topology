/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Quantum.ReversibleCircuit.Sanity
import Canon.Published3.Quantum.SwapCircuit

/-!
# Tests for the exchange of wires by controlled NOTs

* The circuit of one pair exchanges its two bits and keeps all other bits
  (`reversibleCircuit_swapCircuit_pair`), and that of a list is the product of the transpositions
  (`reversibleCircuit_swapCircuit`).
* **Two registers.**  The circuit for the pairs `(i, s + i)`, `i < m`, exchanges the first `m` wires
  with the `m` wires from `s` on (`reversibleCircuit_swapCircuit_block`).
-/

namespace Published3.Quantum

namespace SwapCircuitSanity

open ReversibleCircuitSanity

variable {ι : Type*} [DecidableEq ι]

/-- The controlled NOT with the control `a` and the target `b`. -/
theorem generalizedToffoli_singleton {a b : ι} (h : a ≠ b) (x : ι → Bool) :
    generalizedToffoli {a} b x = Function.update x b (x b ^^ x a) := by
  rw [generalizedToffoli_apply, Finset.erase_eq_of_notMem (by simpa using h.symm)]
  simp

/-- The circuit of two different wires exchanges their bits and keeps the other bits. -/
theorem reversibleCircuit_swapCircuit_pair {a b : ι} (h : a ≠ b) (x : ι → Bool) :
    reversibleCircuit (swapCircuit [(a, b)]) x = x ∘ Equiv.swap a b := by
  change generalizedToffoli {a} b (generalizedToffoli {b} a (generalizedToffoli {a} b x)) = _
  rw [generalizedToffoli_singleton h, generalizedToffoli_singleton h.symm,
    generalizedToffoli_singleton h]
  funext i
  by_cases hb : i = b
  · subst hb
    simp [h, h.symm, Bool.xor_comm, Bool.xor_left_comm]
  · by_cases ha : i = a
    · subst ha
      simp [h, h.symm, Bool.xor_comm, Bool.xor_left_comm]
    · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne]

/-- The circuit of a list of pairs of different wires is the product of the transpositions. -/
theorem reversibleCircuit_swapCircuit {l : List (ι × ι)} (hl : ∀ p ∈ l, p.1 ≠ p.2)
    (x : ι → Bool) :
    reversibleCircuit (swapCircuit l) x =
      x ∘ ((l.map fun p => Equiv.swap p.1 p.2).prod : Equiv.Perm ι) := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    have h1 : swapCircuit (p :: l) = swapCircuit [p] ++ swapCircuit l := by
      simp [swapCircuit]
    rw [h1, reversibleCircuit_append, Equiv.Perm.mul_apply,
      reversibleCircuit_swapCircuit_pair (hl p (by simp)), ih fun q hq => hl q (by simp [hq]),
      List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_assoc]

/-- **Two registers.**  The circuit for the pairs `(i, s + i)` with `i < m`, where `m ≤ s`,
exchanges the wires `0, …, m - 1` with the wires `s, …, s + m - 1` and keeps all other bits. -/
theorem reversibleCircuit_swapCircuit_block {m s : ℕ} (h : m ≤ s) (x : ℕ → Bool) :
    reversibleCircuit (swapCircuit ((List.range m).map fun i => (i, s + i))) x = fun i =>
      if i < m then x (s + i) else if s ≤ i ∧ i < s + m then x (i - s) else x i := by
  induction m with
  | zero =>
    funext i
    simp [swapCircuit, reversibleCircuit]
  | succ m ih =>
    have h1 : swapCircuit ((List.range (m + 1)).map fun i => (i, s + i)) =
        swapCircuit ((List.range m).map fun i => (i, s + i)) ++ swapCircuit [(m, s + m)] := by
      simp [swapCircuit, List.range_succ]
    rw [h1, reversibleCircuit_append, Equiv.Perm.mul_apply, ih (by omega),
      reversibleCircuit_swapCircuit_pair (by omega)]
    funext i
    by_cases h2 : i = m
    · subst h2
      simp
    · by_cases h3 : i = s + m
      · subst h3
        simp [show ¬ s ≤ m by omega, show ¬ s + m < m + 1 by omega]
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h2 h3]
        split_ifs <;> first | rfl | omega

end SwapCircuitSanity

end Published3.Quantum
