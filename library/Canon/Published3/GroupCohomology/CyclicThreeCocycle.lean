/-
The standard 3-cocycles of a finite cyclic group.
-/
import Canon.Lemmas.GroupCohomology.CarryCocycleZMod

/-!
# The standard 3-cocycles of a finite cyclic group

The third cohomology group of the cyclic group `ℤ/n` with values in the nonzero complex numbers
has `n` elements.  They are the classes of explicit 3-cocycles, one for each `n`-th root of unity.

## Main definition

* `Published3.cyclicThreeCocycle n ζ h`: the 3-cocycle of `ℤ/n` that belongs to `ζ`, where `h` says
  that `ζ ^ n = 1`.
-/

namespace Published3

open groupCohomology

/-- The standard 3-cocycle of the cyclic group `ℤ/n` that belongs to an element `ζ` with
`ζ ^ n = 1` of a commutative group `M`, on which `ℤ/n` acts trivially.

Let `i`, `j`, `k` be integers between `0` and `n - 1`. The value at the classes of `i`, `j`, `k` is
`ζ ^ i` when `j + k ≥ n`, and `1` otherwise. So the exponent of `ζ` is `i (j + k - r) / n`, where
`r` is the remainder of `j + k` after division by `n`.

Convention: the source has nonzero complex values and writes `ζ` as a power of a fixed primitive `n`-th root of unity; here `ζ` is any element with `ζ ^ n = 1` of any commutative group.

See more: egno-tensor-categories p.51 -/
def cyclicThreeCocycle {M : Type*} [CommGroup M] (n : ℕ) [NeZero n] (ζ : M) (h : ζ ^ n = 1) :
    mulCocycles₃ (Multiplicative (ZMod n)) M :=
  ⟨carryCocycle₃ n ζ, isMulCocycle₃_carryCocycle₃ h⟩

end Published3
