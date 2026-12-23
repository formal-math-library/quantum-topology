/-
The braid in which one strand runs once around all the strands before it.
-/
import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.Braid.ShuffleTwist

/-!
# Young–Jucys–Murphy braids

In the `k`-th Young–Jucys–Murphy braid the strand `k` crosses the strands before it, one after the
other, and comes back to its place on their other side; the other strands stay where they are.
These braids commute with each other, and their product is the full twist.

## Main definition

* `Published3.Braid.jucysMurphy k`: the Young–Jucys–Murphy braid of the strand `k`.
-/

namespace Published3.Braid

open _root_.Braid

/-- The *Young–Jucys–Murphy braid* of the strand `k` in the braid group on `n` strands:
`(σ (k - 1) * ⋯ * σ 1 * σ 0) * (σ 0 * σ 1 * ⋯ * σ (k - 1))`, in which the strand `k` runs once
around the strands `0, …, k - 1`.  It is trivial for `k = 0`.

See more: elias-hogancamp-torus-link-homology p.22
See more: gorsky-hogancamp-hilbert-schemes-y p.10
Convention: strands and generators are numbered from 0, so that the braid of the strand `k` is the source's `y_(k+1)`. -/
def jucysMurphy {n : ℕ} (k : Fin n) : BraidGroup n :=
  Garside.descRun (BraidGroup.σNat n) 0 k * Garside.ascRun (BraidGroup.σNat n) 0 k

end Published3.Braid
