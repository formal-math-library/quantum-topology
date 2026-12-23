import Canon.Braid.Dehornoy
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Property A of the braid generators

Let `s 0, …, s (n - 2)` be elements of a group `G`, for example the images of the Artin generators
of the braid group on `n` strands under a homomorphism. A word in the letters `σ_j` and `σ_j⁻¹` has
a value in `G`, the product of the elements `s j` and their inverses.

Property A says that a `σ_i`-positive word never has the value `1`. It is one half of the theorem
of Dehornoy behind the ordering `Braid.BraidGroup.DehornoyLT` of the braid groups.

## Main definitions

* `Published.Dehornoy.HasPropertyA s`: the family `s` has Property A.
-/

namespace Published.Dehornoy

open Braid

variable {n : ℕ} {G : Type*} [Group G]

/-- **Property A** of Dehornoy, for a family `s` of elements of a group `G` with the indices of the
Artin generators of the braid group on `n` strands, such as the family of the images of these
generators under a homomorphism: a word in which the generator of least index `i` occurs, and occurs
with exponent `+1` only, has a value in `G` that is not `1`. The value of a word is the product of
its letters, with `s j` in the place of `σ_j` and `(s j)⁻¹` in the place of `σ_j⁻¹`.

See more: P. Dehornoy, I. Dynnikov, D. Rolfsen and B. Wiest, Ordering Braids, Property A
See more: shpilrain-representing-braids-automorphisms p.2
See more: clay-rolfsen-ordered-groups p.86
Convention: stated for every index `i` and for any family in a group; for the Artin generators themselves it says that no braid is both trivial and `i`-positive. -/
def HasPropertyA (s : Fin (n - 1) → G) : Prop :=
  ∀ (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)),
    IsSigmaPositiveWord i w → FreeGroup.lift s (FreeGroup.mk w) ≠ 1

end Published.Dehornoy
