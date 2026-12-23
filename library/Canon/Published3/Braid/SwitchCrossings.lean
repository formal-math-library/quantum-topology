import Canon.Braid.Basic

/-!
# Switching crossings of a braid word

Every letter of a braid word is one crossing of the braid that it draws. Switching the crossings
at some places of the word, so that there the strand that passed over now passes under, replaces
the letters at these places by their inverses.

## Main definitions

* `Published3.switchBraidCrossings w S`: the word `w` with the crossings at the places in `S`
  switched.
-/

namespace Published3

/-- The braid word obtained from the word `w` in the generators of the braid group on `n` strands
and their inverses by switching the crossings at the places in `S`: the letter at a place in `S` is
replaced by its inverse, that is, a letter `σ i` by `(σ i)⁻¹` and a letter `(σ i)⁻¹` by `σ i`, and
all other letters are left unchanged.

See more: goussarov-polyak-viro-virtual p.8
See more: goussarov-polyak-viro-virtual p.8
Convention: the diagram is that of a braid word, a list of letters `(i, b)` with `b = true` for the generator `σ i` and `b = false` for its inverse; its crossings are the places of the letters, numbered from 0. -/
def switchBraidCrossings {n : ℕ} (w : List (Fin (n - 1) × Bool)) (S : Finset (Fin w.length)) :
    List (Fin (n - 1) × Bool) :=
  List.ofFn fun k => if k ∈ S then ((w.get k).1, !(w.get k).2) else w.get k

end Published3
