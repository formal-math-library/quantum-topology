import Canon.Braid.Perm
import Mathlib.RepresentationTheory.Basic

/-!
# The permutation representation of the braid group

The symmetric group on `n` letters acts on `kⁿ` by permuting the basis vectors. Through the
permutation of a braid this is a representation of the braid group on `n` strands. It is the
Burau representation at `t = 1`.

## Main definitions

* `Published.BraidRep.permutationRep k n`: the permutation representation of the braid group on
  `n` strands over `k`.
-/

namespace Published.BraidRep

/-- The **permutation representation** of the braid group on `n` strands over `k`: the braid `β` acts
on `kⁿ` by permuting the basis vectors, and sends the basis vector with index `j` to the one with
index `π j`, where `π` is the permutation of `β`. In coordinates, the entry with index `i` of the
image of a vector `v` is the entry of `v` with index `π⁻¹ i`.

See more: birman-brendle-braids-survey p.46 -/
def permutationRep (k : Type*) [CommSemiring k] (n : ℕ) :
    Representation k (Braid.BraidGroup n) (Fin n → k) where
  toFun β := LinearMap.funLeft k k (Braid.BraidGroup.toPerm n β⁻¹)
  map_one' := by
    rw [inv_one, map_one]
    rfl
  map_mul' β γ := by
    rw [mul_inv_rev, map_mul]
    rfl

end Published.BraidRep
