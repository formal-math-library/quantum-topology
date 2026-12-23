/-
The store of an imperative program with variables and arrays.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar

/-!
# Stores

* `Published.Computability.Store V A`: the values of the variables `V` and the entries of the arrays
  `A` of an imperative program.
-/

namespace Published.Computability

/-- The *store* of an imperative program with integer variables `x ∈ V` and integer arrays `a ∈ A`:
it consists of the current values of the variables and of the current entries `a[0], a[1], …` of
the arrays.

Original citation: Winskel, The Formal Semantics of Programming Languages.
See more: standard notion (Nipkow, Klein, Isabelle/HOL-IMP, theory AExp, type state)
Convention: besides the variables there are arrays; for a language without them take `A` empty. -/
@[ext]
structure Store (V A : Type*) where
  /-- The value of a variable. -/
  var : V → ℤ
  /-- The entries of an array. -/
  arr : A → ℕ → ℤ

end Published.Computability
