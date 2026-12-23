/-
Tseitin's formula of a reversible circuit.
-/
import Mathlib

/-!
# Tseitin's formula of a reversible circuit

Tseitin's transformation writes a circuit as a formula in conjunctive normal form that is
satisfiable exactly when the circuit accepts some input: every gate gets a variable for its output,
and a few clauses say that this variable has the value that the gate computes. Here the circuits are
the reversible ones, made of generalized Toffoli gates, and the formulas are those of the standard
library of Lean, `Std.Sat.CNF`, in which the literal `(v, true)` is the variable `v` and
`(v, false)` is its negation.

## Main definitions

* `Published3.toffoliFormula C t n`: the clauses of a gate with controls `C` and target `t`, for the
  new variable `n`.
* `Published3.circuitFormula gates free out`: the formula of a circuit as a verifier, with the
  certificate on the wires `free` and the answer on the wire `out`.
-/

namespace Published3

open Std.Sat

/-- **Tseitin's clauses of a generalized Toffoli gate** with the control variables `C` and the
target variable `t`, whose output is the new variable `n`: they hold exactly when `n` is the
negation of `t` if all the variables of `C` are true, and equal to `t` otherwise. For every control
`c` there are the clauses `c ∨ ¬t ∨ n` and `c ∨ t ∨ ¬n`, and for all the controls `c₁, …, cₖ`
together the clauses `¬c₁ ∨ ⋯ ∨ ¬cₖ ∨ t ∨ n` and `¬c₁ ∨ ⋯ ∨ ¬cₖ ∨ ¬t ∨ ¬n`.

Original citation: Tseitin, On the complexity of derivation in propositional calculus.
See more: standard notion (Wikipedia, Tseytin transformation (after Tseitin, 1968)) -/
def toffoliFormula {α : Type*} (C : List α) (t n : α) : CNF α where
  clauses := (C.flatMap fun c =>
      [[(c, true), (t, false), (n, true)], [(c, true), (t, true), (n, false)]]).toArray ++
    #[C.map (·, false) ++ [(t, true), (n, true)], C.map (·, false) ++ [(t, false), (n, false)]]

variable {ι : Type*}

/-- The variable that carries the value of the wire `i` after the first `k` gates of a circuit: the
output of the last of these gates that has the target `i`, or the input `i` if there is none. -/
def wireVariable [DecidableEq ι] (gates : List (Finset ι × ι)) : ℕ → ι → ι ⊕ Fin gates.length
  | 0, i => .inl i
  | k + 1, i =>
    if h : ∃ hk : k < gates.length, gates[k].2 = i then .inr ⟨k, h.1⟩ else wireVariable gates k i

/-- **Tseitin's formula of a reversible circuit** that verifies certificates: the certificate is
written on the wires `free`, the other wires start with `false`, and the certificate is accepted
when the wire `out` ends with `true`. The variables are the inputs of the circuit, one for each
wire, and the outputs of its gates. The clauses say that the inputs outside `free` are false, that
every gate computes its output, and that the last value of the wire `out` is true.

Original citation: Tseitin, On the complexity of derivation in propositional calculus.
See more: standard notion (Wikipedia, Tseytin transformation (after Tseitin, 1968))
Convention: a gate is the pair of its set of controls and its target; a target that is listed among the controls is left out there. -/
def circuitFormula [Fintype ι] [LinearOrder ι] (gates : List (Finset ι × ι)) (free : Finset ι)
    (out : ι) : CNF (ι ⊕ Fin gates.length) :=
  ⟨(freeᶜ.sort.map fun i => [(.inl i, false)]).toArray⟩ ++
  ((List.finRange gates.length).map fun k : Fin gates.length =>
    toffoliFormula ((gates[k].1.erase gates[k].2).sort.map (wireVariable gates k))
      (wireVariable gates k gates[k].2) (.inr k)).foldr (· ++ ·) .empty ++
  ⟨#[[(wireVariable gates gates.length out, true)]]⟩

end Published3
