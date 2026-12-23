import Canon.Braid.Homological.HalfTwist
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The homeomorphism of the punctured disc of a braid word

A braid on `n` strands can be seen as a mapping class of the disc with `n` punctures. A word in
the generators and their inverses names more than a mapping class: each letter names a half twist
of two neighbouring punctures, and the product of the half twists is a homeomorphism of the disc
that represents the braid.

## Main definitions

* `Published.Braid.wordHomeomorph n`: the homeomorphisms of the disc with `n` punctures of the
  braid words on `n` strands.
-/

namespace Published.Braid

open _root_.Braid

/-- The homeomorphism of the disc with `n` punctures that a braid word on `n` strands induces. The
punctures are `n` equally spaced points of the real axis. A letter `i` acts by the half twist of
the `i`-th and the next puncture, the inverse of a letter by the inverse half twist, and a word by
the composite of its letters. The homeomorphism fixes the boundary circle and permutes the
punctures; its isotopy class is the braid of the word, seen as a mapping class of the punctured
disc.

See more: birman-brendle-braids-survey p.6
See more: clay-rolfsen-ordered-groups p.88
Convention: letters are numbered from 0 and turn counterclockwise; a product of words is sent to the composite of the homeomorphisms, so the last letter of a word acts first on the disc. -/
noncomputable def wordHomeomorph (n : ℕ) :
    FreeGroup (Fin (n - 1)) →* discHomeoGroup (standardPunctures n) :=
  FreeGroup.lift (halfTwist n)

end Published.Braid
