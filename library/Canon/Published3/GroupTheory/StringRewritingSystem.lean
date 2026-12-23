/-
String rewriting systems.
-/
import Canon.Published.StringRewriting.Step

/-!
# String rewriting systems

A string rewriting system is a finite list of rules `l → r` between words.  A rule is applied to a
word by replacing an occurrence of its left side by its right side.

## Main definitions

* `Published3.StringRewritingSystem α`: the string rewriting systems over the alphabet `α`.
* `Published3.StringRewritingSystem.Step R`: the one-step reduction relation of `R`.
-/

namespace Published3

/-- The finite **string rewriting systems**, or semi-Thue systems, over the alphabet `α`: lists of
rules `(l, r)`, each a pair of words.  The rule `(l, r)` replaces an occurrence of `l` in a word by
`r`.

See more: standard textbooks
Convention: a system is a finite list, so its rules come in an order, the order in which they are tried. -/
abbrev StringRewritingSystem (α : Type*) := List (List α × List α)

/-- The **one-step reduction relation** of a string rewriting system: the word `v` arises from `u`
when an occurrence of the left side of some rule is replaced by the right side of that rule.  It is
the relation `Published.StringRewriting.Step` of the set of rules.

See more: standard textbooks -/
def StringRewritingSystem.Step {α : Type*} (R : StringRewritingSystem α) : List α → List α → Prop :=
  Published.StringRewriting.Step {s | s ∈ R}

end Published3
