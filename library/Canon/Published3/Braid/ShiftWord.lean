import Canon.Published3.Braid.Word

/-!
# Braid words on more strands

A braid word is read on more strands by adding straight strands on both sides.

## Main definitions

* `Published3.shiftWord k h w`: the braid word `w` with `k` straight strands added in front.
-/

namespace Published3

/-- The braid word on `n` strands in which `m` neighbouring strands run like the braid word `w` and
the others, the first `k` and the last `n - k - m`, are straight: a letter of `w` with the index `i`
becomes the letter of the same sign with the index `k + i`. For `k = 0` every letter keeps its
index, and this is the standard inclusion of the words on `m` strands in the words on `n` strands.

See more: standard textbooks -/
def shiftWord {m n : ℕ} (k : ℕ) (h : k + m ≤ n) (w : Braid.Word m) : Braid.Word n :=
  w.map fun a => (⟨k + a.1.val, by omega⟩, a.2)

end Published3
