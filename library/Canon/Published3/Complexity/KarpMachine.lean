/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Complexity.OracleStep
import Canon.Lemmas.TM2.Run

/-!
# The oracle machine of a Karp reduction

A Karp reduction translates the instances of one problem to instances of another problem.  It is the
special case of a Turing reduction in which the oracle is asked once, at the end, and its answer is
the result.

Machines are Mathlib's multi-stack machines `Turing.FinTM2`, and oracle machines run by the step
function `Complexity.oracleStep`.

## Main definitions

* `Published3.Complexity.karpMachine tm Δ`: the oracle machine that carries out the reduction
  computed by the machine `tm`, asks the oracle its result, and returns the answer, a word over `Δ`.
* `Published3.Complexity.karpStep tm Δ O`: its step function with the oracle `O`.
-/

namespace Published3.Complexity

open Turing

/-- A statement of a machine as a statement of the machine with one more stack, over the alphabet
`Δ`, and two more labels: it acts on the old stacks, and where it halts it jumps to the new label
`Sum.inr false`. -/
def thenAsk {K Λ σ : Type} {Γ : K → Type} (Δ : Type) :
    TM2.Stmt Γ Λ σ → TM2.Stmt (TM2.sumΓ Γ fun _ : Unit => Δ) (Λ ⊕ Bool) σ
  | .push k f q => .push (.inl k) f (thenAsk Δ q)
  | .peek k f q => .peek (.inl k) f (thenAsk Δ q)
  | .pop k f q => .pop (.inl k) f (thenAsk Δ q)
  | .load a q => .load a (thenAsk Δ q)
  | .branch p q₁ q₂ => .branch p (thenAsk Δ q₁) (thenAsk Δ q₂)
  | .goto l => .goto fun s => .inl (l s)
  | .halt => .goto fun _ => .inr false

/-- The oracle machine of the Karp reduction that the machine `tm` computes, for an oracle whose
answers are words over the alphabet `Δ`.  It runs `tm`; where `tm` halts, it enters the query state
`Sum.inr false`, with the result of the reduction on the query stack `Sum.inl tm.k₁`; in the answer
state `Sum.inr true` it halts, and its output stack `Sum.inr ()` is the answer stack.

Original citation: Arora, Barak, Computational Complexity.
See more: standard notion (Wikipedia, Many-one reduction, a many-one reduction as a Turing reduction)
Convention: this is the oracle machine by which a Karp reduction is a Turing reduction; it asks the oracle once, at the end, from the output stack of the reduction, copies no word, and returns the answer as it is. -/
def karpMachine (tm : FinTM2) (Δ : Type) : FinTM2 where
  K := tm.K ⊕ Unit
  kFin := @instFintypeSum _ _ tm.kFin _
  k₀ := .inl tm.k₀
  k₁ := .inr ()
  Γ := TM2.sumΓ tm.Γ fun _ => Δ
  Λ := tm.Λ ⊕ Bool
  main := .inl tm.main
  ΛFin := @instFintypeSum _ _ tm.ΛFin _
  σ := tm.σ
  initialState := tm.initialState
  σFin := tm.σFin
  Γk₀Fin := tm.Γk₀Fin
  m := Sum.elim (fun l => thenAsk Δ (tm.m l)) fun _ => .halt

/-- The step function of the oracle machine of a Karp reduction, for the oracle `O`. -/
noncomputable def karpStep (tm : FinTM2) (Δ : Type) (O : List (tm.Γ tm.k₁) → Option (List Δ)) :
    (karpMachine tm Δ).Cfg → Option (karpMachine tm Δ).Cfg :=
  _root_.Complexity.oracleStep (karpMachine tm Δ) (.inl tm.k₁) (.inr ()) (.inr false) (.inr true) O

end Published3.Complexity
