/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Logic.Equiv.Basic

/-!
# The Fredkin gate

The states of a classical register with the wires `ι` are the bit strings `x : ι → Bool`.

## Main definitions

* `Published3.Quantum.fredkin c a b`: the gate that exchanges the wires `a` and `b` under the
  control of the wire `c`.
-/

namespace Published3.Quantum

variable {ι : Type*} [DecidableEq ι]

/-- The **Fredkin gate**, or controlled swap, with the control `c` and the wires `a`, `b`: it
exchanges the bits `x a` and `x b` when the bit `x c` is `1`, and keeps all bits when `x c` is `0`.

See more: standard notion (Saeedi and Markov, Synthesis and Optimization of Reversible Circuits - A Survey,
arXiv:1110.2574, §2.1 (after Fredkin and Toffoli, 1982))
Convention: the gate exchanges when the control is `1`; if the control is one of the two exchanged wires the gate does nothing, so that it is always reversible. -/
def fredkin (c a b : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm
    (fun x => if c ≠ a ∧ c ≠ b ∧ x c = true then x ∘ Equiv.swap a b else x) fun x => by
      by_cases h : c ≠ a ∧ c ≠ b ∧ x c = true
      · have h' : (x ∘ Equiv.swap a b) c = true := by
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h.1 h.2.1, h.2.2]
        simp only [if_pos h, if_pos (show c ≠ a ∧ c ≠ b ∧ _ from ⟨h.1, h.2.1, h'⟩)]
        funext i
        simp
      · simp only [if_neg h]

end Published3.Quantum
