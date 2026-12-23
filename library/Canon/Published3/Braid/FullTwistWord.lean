import Canon.Published3.Braid.SignedWord
import Canon.Published3.Braid.Word
import Mathlib.Data.List.OfFn

/-!
# The word of the full twist

The full twist of `n` strands is the product of the Young–Jucys–Murphy braids, in each of which one
strand runs once around all the strands before it. This file writes these braids as words.

## Main definitions

* `Published3.jucysMurphyWord k`: the word of the braid in which the strand `k` runs once around the
  strands before it.
* `Published3.fullTwistWord n`: the product of these words, a word for the full twist.
-/

namespace Published3

/-- The word `σ (k - 1), …, σ 1, σ 0, σ 0, σ 1, …, σ (k - 1)` of the Young–Jucys–Murphy braid, in
which the strand `k` runs once around the strands `0, …, k - 1`. It is empty for `k = 0`.

See more: gorsky-hogancamp-hilbert-schemes-y p.47
Convention: strands and generators are numbered from `0`, so the word of the strand `k` is the source's `L_{k+1}`. -/
def jucysMurphyWord {n : ℕ} (k : Fin n) : Braid.Word n :=
  let before := List.ofFn fun i : Fin k => (⟨i, by omega⟩ : Fin (n - 1))
  positiveBraidWord (before.reverse ++ before)

/-- The word of the **full twist** of `n` strands: the words of the Young–Jucys–Murphy braids of the
strands `0, 1, …, n - 1`, one after the other. A full twist of the first `m` of `n` strands is this
word for `m` strands, read on `n` strands.

See more: gorsky-hogancamp-hilbert-schemes-y p.47 -/
def fullTwistWord (n : ℕ) : Braid.Word n :=
  (List.finRange n).flatMap jucysMurphyWord

end Published3
