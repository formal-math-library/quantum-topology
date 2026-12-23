/-
Crossing changes of braid words.
-/
import Canon.Braid.Basic

/-!
# Crossing changes of braid words

## Main definitions

* `Published2.Braid.IsCrossingChange`: two braid words differ in the sign of one letter.
-/

namespace Published2.Braid

variable {n : ℕ}

/-- Two braid words differ by a *crossing change*: they are equal up to one letter, which is a
generator in one of them and the inverse of this generator in the other.

See more: standard textbooks
Convention: words are compared letter by letter; the flag of a letter is `true` for a generator and `false` for the inverse of one. -/
def IsCrossingChange (v w : List (Fin (n - 1) × Bool)) : Prop :=
  ∃ u u' i b, v = u ++ (i, b) :: u' ∧ w = u ++ (i, !b) :: u'

end Published2.Braid
