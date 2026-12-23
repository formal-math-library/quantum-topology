import Mathlib.Data.List.Infix
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Words of arrow ends

Arrow diagrams and Gauss diagrams on a long line are recorded by the word that one reads
along the line: each arrow contributes two letters, its tail `Sum.inl a` and its head
`Sum.inr a`. This file holds the operations on such words over an arbitrary type of arrow
names: listing tails and heads, renumbering the arrows in the order of their tails,
exchanging two letters and deleting an arrow.
-/

namespace WKnot

variable {ι : Type*}

/-- The arrows of a word over `ι ⊕ ι`, listed in the order in which their tails occur.
The letter `Sum.inl a` is the tail of the arrow `a`. -/
def tails (w : List (ι ⊕ ι)) : List ι :=
  w.filterMap Sum.getLeft?

/-- The arrows of a word over `ι ⊕ ι`, listed in the order in which their heads occur.
The letter `Sum.inr a` is the head of the arrow `a`. -/
def heads (w : List (ι ⊕ ι)) : List ι :=
  w.filterMap Sum.getRight?

/-- The arrow to which a letter belongs. -/
def arrowOf (x : ι ⊕ ι) : ι :=
  Sum.elim id id x

/-- Rename the arrows of a word by natural numbers: each arrow gets the rank of its tail
among the tails of the word, counted from `0`. -/
def renumber [DecidableEq ι] (w : List (ι ⊕ ι)) : List (ℕ ⊕ ℕ) :=
  w.map (Sum.map (fun a => (tails w).idxOf a) (fun a => (tails w).idxOf a))

/-- Rename the arrows of a signed word by natural numbers: each arrow gets the rank of its
tail among the tails of the word, counted from `0`, and keeps its sign. -/
def renumberSigned [DecidableEq ι] (w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) :
    List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)) :=
  w.map (Sum.map (fun a => ((tails w).idxOf a, a.2)) (fun a => ((tails w).idxOf a, a.2)))

/-- Exchange the two letters `x` and `y` throughout a word. -/
def swapLetters [DecidableEq ι] (x y : ι ⊕ ι) (w : List (ι ⊕ ι)) : List (ι ⊕ ι) :=
  w.map (Equiv.swap x y)

/-- Exchange the letters within each of the three pairs (tail `a`, tail `b`),
(head `a`, tail `c`), (head `b`, head `c`): this is what a third Reidemeister move does to
the three crossings `a` (top over middle), `b` (top over bottom), `c` (middle over bottom). -/
def triangleSwap [DecidableEq ι] (a b c : ι) (w : List (ι ⊕ ι)) : List (ι ⊕ ι) :=
  swapLetters (Sum.inl a) (Sum.inl b)
    (swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w))

/-- Remove an arrow, that is its tail and its head, from a word. -/
def deleteArrow [DecidableEq ι] (a : ι) (w : List (ι ⊕ ι)) : List (ι ⊕ ι) :=
  w.filter (fun x => arrowOf x ≠ a)

/-- The letters `x` and `y` stand next to each other in the word, in either order. -/
def Adjacent [DecidableEq ι] (w : List (ι ⊕ ι)) (x y : ι ⊕ ι) : Prop :=
  [x, y] <:+: w ∨ [y, x] <:+: w

instance [DecidableEq ι] (w : List (ι ⊕ ι)) (x y : ι ⊕ ι) : Decidable (Adjacent w x y) := by
  unfold Adjacent
  infer_instance

/-- `1` if the letter `x` stands immediately before the letter `y` in the word, else `-1`. -/
def orderSign [DecidableEq ι] (w : List (ι ⊕ ι)) (x y : ι ⊕ ι) : ℤˣ :=
  if [x, y] <:+: w then 1 else -1

end WKnot
