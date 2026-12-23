/-
Search problems with a promise.
-/
import Mathlib.Data.Set.Basic

/-!
# Search problems with a promise

In a search problem each input word has certain words as its valid answers, and one of them is to be
found.  A promise restricts the inputs.

## Main definitions

* `Published3.SearchProblem Γ Γ'`: a search problem with a promise.
* `Published3.SearchProblem.IsSolvedBy P f`: the function `f` finds a valid answer on every promised
  input.

The problem of computing a function is in `Canon.Published3.Complexity.FunctionProblem`.
-/

namespace Published3

/-- A **search problem with a promise**: a set of input words, the promise, and a relation that says
which words are valid answers on an input, such that every promised input has a valid answer.

See more: standard textbooks
Convention: words over any two alphabets; inputs outside the promise carry no requirement. -/
structure SearchProblem (Γ Γ' : Type*) where
  /-- The promised inputs. -/
  promise : Set (List Γ)
  /-- The second word is a valid answer on the first. -/
  IsAnswer : List Γ → List Γ' → Prop
  /-- Every promised input has a valid answer. -/
  exists_isAnswer : ∀ x ∈ promise, ∃ y, IsAnswer x y

/-- The function `f` **solves** the search problem `P`: its value on every promised input is a valid
answer.

See more: standard textbooks -/
def SearchProblem.IsSolvedBy {Γ Γ' : Type*} (P : SearchProblem Γ Γ')
    (f : List Γ → List Γ') : Prop :=
  ∀ x ∈ P.promise, P.IsAnswer x (f x)

end Published3
