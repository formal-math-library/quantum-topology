import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The presentation of the modular group by transvections

The elementary matrices `a = (1 1; 0 1)` and `b = (1 0; -1 1)` generate the group `SL(2, ℤ)`, with
the defining relations `a b a = b a b` and `(a b) ^ 6 = 1`. This is the simplest case of
Matsumoto's presentations of mapping class groups: for a torus the two generators stand for the
Dehn twists along a meridian and a longitude.

## Main definitions

* `Published2.ModularGroup.transvectionRelators`: the two relators.
-/

namespace Published2.ModularGroup

/-- The relators of the presentation of `SL(2, ℤ)`, the mapping class group of the torus, by two
generators `a` and `b` that satisfy `a b a = b a b` and `(a b) ^ 6 = 1`.

See more: paris-braid-groups-artin p.44 -/
def transvectionRelators : Set (FreeGroup (Fin 2)) :=
  {.of 0 * .of 1 * .of 0 * (.of 1 * .of 0 * .of 1)⁻¹, (.of 0 * .of 1) ^ 6}

end Published2.ModularGroup
