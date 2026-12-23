import Canon.Lemmas.Braid.Geometric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# The linking matrix of a closed braid

A word in the Artin generators of the braid group on `n` strands and their inverses is a list of
pairs `(i, b)`, read as `σ i` when `b` is true and as its inverse otherwise, as in Mathlib's free
groups.  Closing the braid of such a word gives an oriented link whose components are the cycles
of the permutation of the braid.  With the blackboard framing of the closed braid diagram this
is a framed link, and its linking matrix can be read off the word.

## Main definitions

* `ReshetikhinTuraev.Component w`: the components of the closure of the word `w`.
* `ReshetikhinTuraev.crossing w a b`: the signed number of crossings of two strands.
* `ReshetikhinTuraev.linkingMatrix w`: the linking matrix of the closure with its blackboard
  framing.
-/

namespace ReshetikhinTuraev

open Equiv

variable {n : ℕ}

/-- The components of the closure of a braid word on `n` strands: the cycles of the permutation
of its strands, as the quotient of the set of positions by the relation of lying in the same
cycle. -/
def Component (w : List (Fin (n - 1) × Bool)) : Type :=
  Quotient (Perm.SameCycle.setoid (Braid.strandPerm w))

namespace Component

/-- The component of the closure of `w` that passes through the position `a`. -/
def mk (w : List (Fin (n - 1) × Bool)) (a : Fin n) : Component w :=
  Quotient.mk (Perm.SameCycle.setoid (Braid.strandPerm w)) a

instance instDecidableEq (w : List (Fin (n - 1) × Bool)) : DecidableEq (Component w) :=
  @Quotient.decidableEq _ (Perm.SameCycle.setoid (Braid.strandPerm w))
    (fun a b => inferInstanceAs (Decidable (Perm.SameCycle (Braid.strandPerm w) a b)))

instance instFintype (w : List (Fin (n - 1) × Bool)) : Fintype (Component w) :=
  @Quotient.fintype _ _ (Perm.SameCycle.setoid (Braid.strandPerm w))
    (fun a b => inferInstanceAs (Decidable (Perm.SameCycle (Braid.strandPerm w) a b)))

end Component

/-- The signed number of crossings between two strands of a braid word, when the strand that is
now in position `x` started in position `p x`.  Strands are named by the positions `a`, `b` in
which they start.  A letter `(i, e)` is a crossing of the strands in positions `i` and `i + 1`,
counted `1` when `e` is true and `-1` otherwise, after which these two strands have changed
places. -/
def crossingAux : List (Fin (n - 1) × Bool) → Perm (Fin n) → Fin n → Fin n → ℤ
  | [], _, _, _ => 0
  | l :: w, p, a, b =>
    (if (a = p ⟨l.1.val, by omega⟩ ∧ b = p ⟨l.1.val + 1, by omega⟩) ∨
        (a = p ⟨l.1.val + 1, by omega⟩ ∧ b = p ⟨l.1.val, by omega⟩) then
      (if l.2 then 1 else -1) else 0) +
      crossingAux w (p * Braid.BraidGroup.adjSwap n l.1) a b

/-- The signed number of crossings in a braid word between the strand that starts in position
`a` and the strand that starts in position `b`: a letter `σ i` counts `1`, its inverse `-1`. -/
def crossing (w : List (Fin (n - 1) × Bool)) (a b : Fin n) : ℤ :=
  crossingAux w 1 a b

/-- The linking matrix of the closure of a braid word with its blackboard framing, indexed by
the components of the closure.  The entry at two components is half the signed number of
crossings between a strand of the first and a strand of the second, where a crossing of two
strands of one component is counted twice.  So the entry at two different components is their
linking number, and a diagonal entry is the signed number of crossings of a component with
itself, which is its framing.

See more: beke-hayden-tour-dimension-four p.7
Convention: the framed link is given as the closure of a braid word with its blackboard framing, its components the cycles of the braid's permutation; `σ i` is a positive crossing, its inverse a negative one, all strands running the same way; a component's framing is the writhe of its own diagram. -/
def linkingMatrix (w : List (Fin (n - 1) × Bool)) : Matrix (Component w) (Component w) ℤ :=
  fun c d =>
    (∑ a, ∑ b, if Component.mk w a = c ∧ Component.mk w b = d then crossing w a b else 0) / 2

end ReshetikhinTuraev
