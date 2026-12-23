import Canon.Lemmas.Links3.Braid.KeepStrands

/-!
# Forgetting strands of a braid

Some of the strands of a braid are pulled out. The others, with their numbers closed up, form a
braid on fewer strands.

## Main definitions

* `Published3.Braid.keepStrands S h β`: the braid of the strands of `β` that start at the places in
  `S`.
-/

namespace Published3.Braid

open _root_.Braid

variable {n k : ℕ}

/-- The braid on `k` strands that is left of the braid `β` on `n` strands when only the `k` strands
that start at the places in `S` are **kept** and the other strands are pulled out. The places of a
braid are numbered from left to right, and a strand starts at the end of the first letter of a word.
Read along a word for `β`, a crossing of two kept strands stays, and all other crossings disappear.

See more: birman-brendle-braids-survey p.9
See more: rolfsen-tutorial-braid-groups p.5
Convention: places are numbered from 0, and the kept strands are renumbered in their order at every height; the sources pull out one strand, here any number of them, and on pure braids this is a homomorphism. -/
def keepStrands (S : Finset (Fin n)) (h : S.card = k) (β : BraidGroup n) : BraidGroup k :=
  ((keepHom n k β).unop (⟨S, h⟩, 1)).2

end Published3.Braid
