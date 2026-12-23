/-
A braid word read on more strands.
-/
import Mathlib.Data.Fin.Basic

/-!
# A braid word read on more strands

Straight strands can be put to the right of a braid.  On words in the Artin generators this
changes nothing but the number of strands.

## Main definition

* `Published2.Braid.widen h w`: the braid word `w` read on more strands.
-/

namespace Published2.Braid

/-- A braid word `w` on `k` strands read as a word on `m ≥ k` strands: the word with the same
generators and exponents.  It describes the braid `w` beside `m - k` straight strands, so this is
the standard inclusion of the braid group `B_k` into `B_m` on the level of words.

See more: cdm-vassiliev-book p.361
Convention: the added strands are the last ones, on the right; a word is a list of letters, `(i, true)` being the generator with index `i`, counted from `0`, and `(i, false)` its inverse. -/
def widen {k m : ℕ} (h : k ≤ m) (w : List (Fin (k - 1) × Bool)) : List (Fin (m - 1) × Bool) :=
  w.map fun a => (Fin.castLE (Nat.sub_le_sub_right h 1) a.1, a.2)

end Published2.Braid
