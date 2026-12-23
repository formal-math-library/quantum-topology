/-
Braid words for the Brunnian tangles of the moves of Goussarov and Habiro, after Chmutov, Duzhin
and Mostovoy, Introduction to Vassiliev knot invariants, §14.2.1.
-/
import Canon.Knot.GoussarovMove

/-!
# Words of the Brunnian braids

The move `M_n` of Goussarov and Habiro (`Knot.IsGoussarovMove`) replaces a Brunnian tangle `B_n`
with `n + 2` strands by `n + 2` parallel strands.  The tangle `B_n` is a pure braid, an iterated
commutator of clasps of neighbouring strands.

## Main definition

* `Published2.Braid.brunnianWord n`: a word for the braid `B_n` in the Artin generators.
-/

namespace Published2.Braid

/-- A word for the Brunnian tangle `B_n` in the Artin generators `σ 0, …, σ n` of the braid group
on `n + 2` strands and their inverses.

The clasp of the strands `i` and `i + 1` is `σ i ^ 2`.  The word for `B_0` is the clasp `σ 0 ^ 2`
of two strands.  The word for `B_(n + 1)` is the commutator `c * a * c⁻¹ * a⁻¹`, where `c` is the
word for `B_n` on the first `n + 2` strands and `a = σ (n + 1) ^ 2` is the clasp of the last two
strands.  When any one of its strands is removed, the braid becomes trivial.

See more: cdm-vassiliev-book p.418 ; cdm-vassiliev-book p.419
Convention: the source draws `B_n`; here it is the pure braid of the iterated commutator of the clasps of neighbouring strands, as for `Knot.IsGoussarovMove`; the letter `(i, true)` is the generator `σ i` and `(i, false)` its inverse, and generators are numbered from 0. -/
def brunnianWord (n : ℕ) : List (Fin (n + 2 - 1) × Bool) :=
  Knot.IsGoussarovMove.brunnianWord n

end Published2.Braid
