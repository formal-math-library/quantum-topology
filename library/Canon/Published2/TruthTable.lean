/-
Truth-table reductions between function problems.
-/
import Canon.Complexity.Basic

/-!
# Polynomial-time truth-table reductions

An algorithm for one problem may ask for the solutions of instances of another problem. In a
truth-table reduction, also called a non-adaptive reduction, it writes down all its questions before it
gets the first answer. Function problems are presented as in `Complexity.InFP`.

## Main definitions

* `Published2.TruthTable.PolyTimeReducible enc₁ out₁ f₁ enc₂ out₂ f₂`: the first function problem is
  polynomial-time truth-table reducible to the second one.
-/

open Complexity

namespace Published2.TruthTable

/-- A list written as one word: the words `enc a` of its members `a` in turn, each of them after a
separator. -/
def listCode {α Γ : Type} (enc : α → List Γ) (l : List α) : List (Option Γ) :=
  l.flatMap fun a => none :: (enc a).map some

/-- An instance and a list of answers written as one word: first the word of the instance, then that of
the list, the letters of the two being told apart by a mark. -/
def withAnswers {α β Γ Γ' : Type} (enc : α → List Γ) (out : β → List Γ') (x : α × List β) :
    List (Γ ⊕ Option Γ') :=
  (enc x.1).map Sum.inl ++ (listCode out x.2).map Sum.inr

/-- The function problem `f₁` (instances written by `enc₁`, values by `out₁`) is **polynomial-time
truth-table reducible** to the function problem `f₂` (instances written by `enc₂`, values by `out₂`).
There are two functions computable in polynomial time. One of them, `queries`, sends each instance `a`
of the first problem to a list of instances of the second. The other, `evaluate`, finds the value
`f₁ a` from `a` and the list of the values of `f₂` at these instances. The length of these values is at
most a polynomial in the length of `a`.

See more: standard textbooks
Convention: the reduction is between function problems, and the evaluator gets the instance itself instead of a truth table computed from it; for decision problems the values are single letters and the bound on their length holds by itself. Instances and values have injective codes, as in `Complexity.InFP`. -/
def PolyTimeReducible {α₁ β₁ α₂ β₂ Γ₁ Γ₁' Γ₂ Γ₂' : Type} (enc₁ : α₁ → List Γ₁)
    (out₁ : β₁ → List Γ₁') (f₁ : α₁ → β₁) (enc₂ : α₂ → List Γ₂) (out₂ : β₂ → List Γ₂')
    (f₂ : α₂ → β₂) : Prop :=
  ∃ (queries : α₁ → List α₂) (evaluate : α₁ × List β₂ → β₁),
    InFP enc₁ (listCode enc₂) queries ∧ InFP (withAnswers enc₁ out₂) out₁ evaluate ∧
      (∃ p : Polynomial ℕ, ∀ a, ∀ b ∈ queries a, (out₂ (f₂ b)).length ≤ p.eval (enc₁ a).length) ∧
        ∀ a, f₁ a = evaluate (a, (queries a).map f₂)

end Published2.TruthTable
