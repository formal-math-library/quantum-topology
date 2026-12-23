/-
The parameters of the framed Homfly skein for the quantum invariants of SU(N).
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Units.Basic

/-!
# The parameters of the framed Homfly skein for `SU(N)`

The framed Homfly skein has the parameters `x`, `v` and `s`, with the relations
`x⁻¹ X₊ - x X₋ = (s - s⁻¹) X₀` for the crossings, `x v⁻¹` for a positive curl and
`(v⁻¹ - v) / (s - s⁻¹)` for a trivial circle.  For every `N` the invariants of the fundamental
representation of the quantum group `SU(N)_q` are the values at special parameters.

## Main definition

* `Published3.homflyRankParameters t N`: the values of `(x, v, s)` for `SU(N)`, `t = s^(1/N)`.
-/

namespace Published3

/-- The values of the parameters `(x, v, s)` of the framed Homfly skein at which it gives the
invariants of links coloured by the fundamental representation of the quantum group `SU(N)_q`:
`x = s^(-1/N)`, `v = s^(-N)` and `s` itself, where `q = s²`. They are written with the root
`t = s^(1/N)`, as `x = t⁻¹`, `v = t^(-N²)` and `s = t^N`.

See more: aiston-morton-idempotents-hecke p.2
Convention: the source takes `s = exp (h/2)` and `x = exp (-h/(2N))`, power series in `h`; here `t` is any unit of a commutative ring. -/
def homflyRankParameters {R : Type*} [CommRing R] (t : Rˣ) (N : ℕ) : Rˣ × Rˣ × Rˣ :=
  (t⁻¹, (t ^ (N * N))⁻¹, t ^ N)

end Published3
