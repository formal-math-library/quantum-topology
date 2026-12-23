/-
Colours of the SU(2) and SO(3) theories at a level, and the scalars attached to them.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range

/-!
# Colours at a level

The skein-theoretic Witten–Reshetikhin–Turaev theories at level `r` label curves, boundary
components and marked points by *colours*.  In the SU(2) theory the colours are the integers
`0, …, r - 2`; in the SO(3) theory (`r` odd) only the even ones are used.  Each colour `c` comes
with the scalar `λ_c = -(A ^ (2 * c + 2) + A ^ (-(2 * c + 2)))`, where `A` is the parameter of the
Kauffman bracket, and with the twist `μ_c = (-1) ^ c * A ^ (c * (c + 2))`.

## Main definitions

* `QuantumRep.colours r`: the finite set `{0, …, r - 2}`.
* `QuantumRep.evenColours r`: its even members.
* `QuantumRep.peripheralValue A c`: the scalar `λ_c` at the parameter `A`.
* `QuantumRep.twistValue A c`: the twist `μ_c` at the parameter `A`.
-/

namespace QuantumRep

/-- The colours at level `r`: the natural numbers `0, 1, …, r - 2`.

See more: detcherry-kalfagianni-yang-tv-volume p.8
Convention: below the source's range `r ≥ 3` the formula is kept: `{0}` at `r = 2`, empty for `r ≤ 1`. -/
def colours (r : ℕ) : Finset ℕ :=
  Finset.range (r - 1)

/-- The even colours at level `r`: the even numbers among `0, 1, …, r - 2`.  For odd `r` these are
`0, 2, …, r - 3`, the colours of the SO(3) theory.

See more: detcherry-kalfagianni-yang-tv-volume p.10; detcherry-kalfagianni-gromov-norm p.7
Convention: the same formula is kept for even `r` and for `r < 3`, where the sources define no such set. -/
def evenColours (r : ℕ) : Finset ℕ :=
  (colours r).filter fun c => Even c

/-- The scalar `λ_c = -(q ^ (c + 1) + q ^ (-(c + 1)))`, `q = A ^ 2`, of the colour `c`, written
in the parameter `A`.  At `c = 0` it is the value `-(A ^ 2 + A ^ (-2))` of a trivial loop.

See more: korinman-stated-skein-survey p.40
Convention: `A` ranges over any field; at `A = 0`, which is no parameter of a skein module, the formula is kept with `0⁻¹ = 0`. -/
def peripheralValue {K : Type*} [Field K] (A : K) (c : ℕ) : K :=
  -(A ^ (2 * c + 2) + A⁻¹ ^ (2 * c + 2))

/-- The twist `μ_c = (-1) ^ c * A ^ (c * (c + 2))` of the colour `c`: the scalar by which one
full twist of a band coloured `c` changes a skein.  At `c = 1` it is the value `-A ^ 3` of a
kink in the Kauffman bracket.

See more: rowell-stong-wang-classification-mtc p.40
Convention: the exponent is positive, as on the cited page; the twist of the opposite handedness is the inverse, the value at `A⁻¹`. -/
def twistValue {K : Type*} [Field K] (A : K) (c : ℕ) : K :=
  (-1) ^ c * A ^ (c * (c + 2))

end QuantumRep
