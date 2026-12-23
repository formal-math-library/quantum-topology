/-
The elementary moves between braid words.
-/
import Mathlib.Data.Fin.Basic

/-!
# The elementary moves between braid words

Two words in the Artin generators and their inverses represent the same braid exactly when one is
carried to the other by free cancellations and applications of Artin's relations, in both
directions.  This file holds one such step.

## Main definitions

* `Published2.Braid.IsWordMove w w'`: the word `w'` arises from the word `w` by one move.
-/

namespace Published2.Braid

/-- One move between words in the Artin generators of the braid group on `n` strands and their
inverses.  Inside a word, between any beginning `u` and any end `v`, it is the cancellation of a
letter against its inverse, the exchange of two generators whose indices differ by at least two, or
the braid relation between two neighbouring generators.

See more: standard textbooks
Convention: the letter `(i, true)` is the generator with index `i`, counted from `0`, and `(i, false)` its inverse; each relation is a move in one direction only, which starts with the smaller index; words of the same braid are joined by moves and their inverses. -/
inductive IsWordMove {n : ℕ} :
    List (Fin (n - 1) × Bool) → List (Fin (n - 1) × Bool) → Prop
  /-- A letter and its inverse cancel. -/
  | cancel (u v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (b : Bool) :
      IsWordMove (u ++ [(i, b), (i, !b)] ++ v) (u ++ v)
  /-- Generators that are not neighbours are exchanged. -/
  | exchange (u v : List (Fin (n - 1) × Bool)) {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
      IsWordMove (u ++ [(i, true), (j, true)] ++ v) (u ++ [(j, true), (i, true)] ++ v)
  /-- The braid relation between two neighbours. -/
  | braid (u v : List (Fin (n - 1) × Bool)) {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
      IsWordMove (u ++ [(i, true), (j, true), (i, true)] ++ v)
        (u ++ [(j, true), (i, true), (j, true)] ++ v)

end Published2.Braid
