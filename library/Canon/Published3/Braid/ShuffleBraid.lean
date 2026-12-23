import Batteries.Data.List.Basic
import Canon.Published3.Braid.ShiftWord
import Canon.Published3.Braid.SignedWord
import Mathlib.Data.Bool.Count

/-!
# Shuffle braids

A sequence `v` of zeros and ones shuffles two groups of strands, which keep their order: the first
strands, one for each zero, go to the places of the zeros, and the others to the places of the ones.
Hogancamp and Mellit compute the homology of torus links from the braids in which two such shuffles
are joined by a crossing of cables.

## Main definitions

* `Published3.shuffleWord v`: the braid `α_v`, as a positive braid word.
* `Published3.shufflePairWord v w h`: the braid `(1_n ⊔ α_v) X_{m,n} (1_m ⊔ β_w)`.
-/

namespace Published3

/-- The **shuffle braid** `α_v` of a sequence `v` of zeros (`false`) and ones (`true`), on as many
strands as `v` has members, as a positive braid word. If the zeros of `v` are in the places
`i_1 < ⋯ < i_k`, it is the product of the runs `σ_{i_j - 1} ⋯ σ_{j + 1} σ_j` for `j = 1, …, k`. It
is the positive lift of the permutation that sends `1, …, k` to the places of the zeros and the
other numbers to the places of the ones, both in increasing order. The word read backwards is the
braid `β_v`, the positive lift of the inverse permutation.

See more: hogancamp-mellit-torus-link-homology p.12
See more: hogancamp-mellit-torus-link-homology p.13
Convention: generators and places are numbered from 0 in the code; the runs are those of the source's inductive rule, and its closed formula prints `i_j` for `i_j - 1`. -/
def shuffleWord (v : List Bool) : Braid.Word v.length :=
  positiveBraidWord <| (v.findIdxs not).zipIdx.flatMap fun (i, j) =>
    ((List.finRange (v.length - 1)).filter fun s => j ≤ s.val ∧ s.val < i).reverse

/-- Two sequences with the same number of ones: the zeros of one and the members of the other are
as many as the other way round. -/
theorem count_false_add_length {v w : List Bool} (h : v.count true = w.count true) :
    v.count false + w.length = w.count false + v.length := by
  rw [← v.count_true_add_count_false, ← w.count_true_add_count_false, h]
  lia

/-- The braid `(1_n ⊔ α_v) X_{m,n} (1_m ⊔ β_w)` of two sequences `v` and `w` with the same number of
ones, where `m` and `n` are the numbers of their zeros, as a positive braid word. Its middle factor
`X_{m,n}` crosses `m` strands with the next `n` strands, as the shuffle braid of `n` ones followed
by `m` zeros does, and leaves the remaining strands straight.

See more: hogancamp-mellit-torus-link-homology p.4
See more: hogancamp-mellit-torus-link-homology p.13
Convention: on p.4 both sequences have a single one; for more of them this is the braid of the complex `C(v, w)` without its projector. -/
def shufflePairWord (v w : List Bool) (h : v.count true = w.count true) :
    Braid.Word (w.count false + v.length) :=
  shiftWord (w.count false) le_rfl (shuffleWord v) ++
    shiftWord 0 (by grind)
      (shuffleWord (List.replicate (w.count false) true ++ List.replicate (v.count false) false)) ++
    shiftWord (v.count false) (count_false_add_length h).le (shuffleWord w).reverse

end Published3
