/-
Orientable quadratic words in signed letters.
-/
import Mathlib.Data.List.Nodup

/-!
# Orientable quadratic words

A word in letters and their inverses is quadratic if each letter that occurs in it, with either
sign, occurs exactly twice.  It is orientable if of the two occurrences one has the sign `+1` and
the other the sign `-1`.  The edges of a polygon that bears such a word can be glued in pairs to an
oriented closed surface.

## Main definition

* `Published3.IsOrientableQuadratic w`: the word `w` is quadratic and orientable.
-/

namespace Published3

/-- The word `w` in signed letters is *quadratic* and *orientable*: each letter occurs in it exactly
twice, once with the sign `+1` and once with the sign `-1`, or not at all.  A signed letter is a
pair `(a, b)`, which stands for `a` if `b` is true and for `a⁻¹` if `b` is false, as in the words of
Mathlib's `FreeGroup`.  So the signed letters of `w` are different, and the inverse of each of them
occurs as well.

See more: standard notion (quadratic words: Lysenok, Myasnikov, A polynomial bound on solutions of quadratic
equations in free groups, arXiv:1107.1707, Section 1) -/
def IsOrientableQuadratic {α : Type*} (w : List (α × Bool)) : Prop :=
  w.Nodup ∧ ∀ x ∈ w, (x.1, !x.2) ∈ w

end Published3
