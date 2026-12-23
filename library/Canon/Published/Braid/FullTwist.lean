import Canon.Braid.Positive
import Canon.Lemmas.Braid.GammaGroup.Shift

/-!
# The full twist on a block of strands

The Garside element `Δ` is a positive half twist of all the strands of a braid, and its square is
the full twist of all the strands. A full twist can also be performed on a block of neighbouring
strands only, while the other strands stay straight.

## Main definitions

* `Published.Braid.fullTwist a j h`: the full twist on the strands `a, …, a + j` of `n` strands.
-/

namespace Published.Braid

open _root_.Braid

/-- The full twist on the strands `a, a + 1, …, a + j` in the braid group on `n` strands: the
square of the half twist on these `j + 1` strands, which is the Garside element `Δ` of the braid
group on `j + 1` strands, performed on the strands `a, …, a + j`. The other strands are straight.
For `a = 0` and `n = j + 1` it is the full twist `Δ ^ 2` of all the strands.

See more: birman-brendle-braids-survey p.62; entries p.8668
Convention: strands are numbered from 0, so that the strand `a` is the strand a + 1 of the sources and `σ i` crosses the strands `i` and `i + 1`; the sources twist all the strands, here the strands outside the block are added as straight strands. -/
def fullTwist {n : ℕ} (a j : ℕ) (h : a + j < n) : BraidGroup n :=
  BraidGroup.shiftHom a (n := j + 1) (by omega) (garside (j + 1)) ^ 2

end Published.Braid
