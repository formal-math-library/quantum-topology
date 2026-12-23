/-
Algorithms that solve the word problem for a class of groups.
-/
import Mathlib.Computability.Partrec
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Solutions of the word problem

A group is given by generators, and words in them and their inverses represent its elements. A
solution of the word problem is an algorithm which decides whether a word represents the unit
element, for one group or for all the groups of a class.

## Main definition

* `Published2.SolvesWordProblem s A`: the algorithm `A` solves the word problem for the groups with
  the generators `s a`.
-/

namespace Published2

/-- The function `A` is a **solution of the word problem** for the class of groups `G a` with the
generators `s a 0, …, s a (n a - 1)`: it is computable, and for every word in the generators of
`G a` and their inverses, given by the numbers of its letters and their signs, it says whether the
word represents the unit element.

See more: rolfsen-tutorial-braid-groups p.8
Convention: one algorithm for all groups of the class, which may have a single member; a letter is the number of a generator with the value `true`, or `false` for the inverse, and nothing is asked of lists with other numbers. -/
structure SolvesWordProblem {α : Type*} [Primcodable α] {G : α → Type*} [∀ a, Group (G a)]
    {n : α → ℕ} (s : ∀ a, Fin (n a) → G a) (A : α → List (ℕ × Bool) → Bool) : Prop where
  /-- The function is computable. -/
  computable : Computable₂ A
  /-- It decides which words represent the unit element. -/
  eq_true_iff (a : α) (w : List (Fin (n a) × Bool)) :
    A a (w.map fun p => (↑p.1, p.2)) = true ↔ FreeGroup.lift (s a) (FreeGroup.mk w) = 1

end Published2
