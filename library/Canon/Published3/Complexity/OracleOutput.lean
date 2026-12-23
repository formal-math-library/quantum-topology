/-
The output of an oracle machine within a time bound.
-/
import Canon.Complexity.OracleStep

/-!
# The output of an oracle machine

## Main definitions

* `Published3.OracleOutputsWithin`: an oracle machine halts with a given output within a given
  number of steps.
-/

open Turing

namespace Published3

/-- The **oracle machine** `tm`, with the query stack `kq`, the answer stack `ka`, the query state
`qs` and the answer state `as`, **outputs** the word `v` on the input `w` within `t` steps, when it
runs with the oracle `O`: started with `w` on its input stack it reaches after at most `t` steps its
halting configuration with `v` on the output stack.  A question to the oracle and its answer are one
step.

See more: standard textbooks
Convention: the machines are Mathlib's multi-stack machines with the steps of `Complexity.oracleStep`; in the halting configuration all stacks but the output stack are empty, as in `Turing.haltList`. -/
def OracleOutputsWithin (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ)
    (O : List (tm.Γ kq) → Option (List (tm.Γ ka))) (w : List (tm.Γ tm.k₀)) (v : List (tm.Γ tm.k₁))
    (t : ℕ) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (Complexity.oracleStep tm kq ka qs as O)
    (initList tm w) (some (haltList tm v)) t)

end Published3
