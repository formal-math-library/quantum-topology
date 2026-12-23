/-
Unate functions.
-/
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Notation

/-!
# Unate functions

A truth function is unate when it is monotone or antitone in each of its variables, so that in some
formula for it no variable occurs both negated and not negated.

## Main definitions

* `Published2.Unate.IsUnate f`: the function `f` is unate.
-/

namespace Published2.Unate

/-- A function `f` of variables `x i` is *unate* if it is monotone or antitone in each variable: for
every `i`, either `f` never decreases when `x i` grows and the other variables are kept fixed, or
`f` never increases then. A truth function is the case in which the variables and the function have
the values `false < true`.

See more: standard textbooks
Convention: the variables may take their values in any preordered set, and so may the function, in the place of truth values; there may be infinitely many variables. -/
def IsUnate {ι α β : Type*} [Preorder α] [Preorder β] (f : (ι → α) → β) : Prop :=
  ∀ i, (∀ x y : ι → α, (∀ j, j ≠ i → x j = y j) → x i ≤ y i → f x ≤ f y) ∨
    ∀ x y : ι → α, (∀ j, j ≠ i → x j = y j) → x i ≤ y i → f y ≤ f x

end Published2.Unate
