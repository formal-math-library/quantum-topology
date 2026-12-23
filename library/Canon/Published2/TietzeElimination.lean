import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Elimination of a generator

A presentation in which a generator `a` is equal to a word `T` in the other generators can be
written without `a`: in every relation `a` is replaced by `T`. This is one of the Tietze
transformations.

## Main definitions

* `Published2.Tietze.eliminate a T`: the substitution of `T` for `a`, as a homomorphism of free
  groups.
-/

namespace Published2.Tietze

variable {α : Type*} [DecidableEq α]

/-- The **elimination of the generator `a`** by means of a word `T` in the other generators: the
homomorphism from the free group on all generators to the free group on the generators other than
`a` that replaces `a` by `T` in every word and leaves the other generators as they are.

See more: standard textbooks -/
def eliminate (a : α) (T : FreeGroup {x : α // x ≠ a}) :
    FreeGroup α →* FreeGroup {x : α // x ≠ a} :=
  FreeGroup.lift fun x => if h : x = a then T else FreeGroup.of ⟨x, h⟩

end Published2.Tietze
