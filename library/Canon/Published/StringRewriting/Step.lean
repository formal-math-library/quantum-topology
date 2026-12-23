/-
The single-step reduction relation of a string-rewriting system.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Defs

/-!
# String-rewriting systems

A string-rewriting system, or semi-Thue system, on an alphabet is a set `R` of pairs of words, the
rules. A word is rewritten by finding in it the left side of a rule and putting the right side in
its place.

## Main definitions

* `Published.StringRewriting.Step R u v`: the word `u` is rewritten to the word `v` by one
  application of one rule of `R`.
-/

namespace Published.StringRewriting

/-- The single-step reduction relation of the string-rewriting system `R`, a set of pairs of words
over the alphabet `α`: the word `u` is rewritten to the word `v` in one step if `u = x l y` and
`v = x r y` for a rule `(l, r)` of `R` and words `x` and `y`.

See more: standard textbooks
Convention: the alphabet and the set of rules may be infinite, and either side of a rule may be the empty word. -/
def Step {α : Type*} (R : Set (List α × List α)) (u v : List α) : Prop :=
  ∃ s ∈ R, ∃ x y, u = x ++ s.1 ++ y ∧ v = x ++ s.2 ++ y

end Published.StringRewriting
