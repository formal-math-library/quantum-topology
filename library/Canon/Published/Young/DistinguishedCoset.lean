/-
Distinguished representatives of the left cosets of a Young subgroup.
-/
import Canon.GroupTheory.Perm.Length

/-!
# Distinguished coset representatives of a Young subgroup

A map `r` from the points `0, …, n` to a set of rows cuts the points into rows. The permutations
`u` that keep every point in its row form the Young subgroup `S_r` of the symmetric group. Each
left coset `w S_r` has exactly one element of least length, the distinguished one: it is the
element that is increasing on every row.

## Main definitions

* `Published.Young.distinguishedCosetReps r`: the set of the distinguished left coset
  representatives of `S_r`.
-/

namespace Published.Young

open Equiv

variable {n : ℕ} {ι : Type*}

/-- The set of *distinguished left coset representatives* of the Young subgroup `S_r` of the
symmetric group on the points `0, …, n`. Here `r` gives the row of each point, and `S_r` consists
of the permutations `u` with `r (u a) = r a` for every point `a`. A permutation `w` is
distinguished if no element `w u`, `u ∈ S_r`, of its left coset is shorter than `w`.

See more: crampe-d-andecy-fused-braids-centralisers p.14
Convention: the points are numbered from 0, and products of permutations are compositions of maps, the right factor first; in the source the rows consist of consecutive points, which is the case of a weakly increasing `r`; the distinguished right coset representatives are the inverses of these. -/
def distinguishedCosetReps (r : Fin (n + 1) → ι) : Set (Perm (Fin (n + 1))) :=
  {w | ∀ u : Perm (Fin (n + 1)), (∀ a, r (u a) = r a) → w.wordLength ≤ (w * u).wordLength}

end Published.Young
