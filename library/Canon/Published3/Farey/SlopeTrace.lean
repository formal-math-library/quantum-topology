import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Order.Basic

/-!
# Traces of the slopes of a four-holed sphere

The essential simple closed curves on the four-holed sphere have slopes in `ℚ ∪ {∞}`: the slope
`a / q` is given by the vector `(q, a)` of `ℤ²`, with coprime coordinates, up to sign.  In a
representation of the fundamental group into `SL₂` for which the four boundary curves have the same
trace, the traces `τ` of the slopes satisfy `τ (u + v) + τ (u - v) = κ - τ u * τ v` for every basis
`u`, `v` of `ℤ²`, with `κ` twice the square of that trace.  So the traces of three slopes determine
all of them.

## Main definitions

* `Published3.Farey.traceRecursion κ x y z m n`: the trace of `m e₁ + n e₂` when `e₁`, `e₂` and
  `e₁ - e₂` have the traces `x`, `y` and `z`.
* `Published3.Farey.slopeTrace c y v`: the trace of the slope `v` on the sphere around a trivial
  tangle.
-/

namespace Published3.Farey

variable {R : Type*} [CommRing R]

/-- **Farey recursion** for traces.  Let `τ` be a function on the slopes of the four-holed sphere
such that `τ (u + v) + τ (u - v) = κ - τ u * τ v` for every basis `u`, `v` of `ℤ²`.  If it has the
values `x`, `y` and `z` at `e₁`, `e₂` and `e₁ - e₂` for one basis `e₁`, `e₂`, then
`traceRecursion κ x y z m n` is its value at `m e₁ + n e₂`.  This is found by Euclid's algorithm,
which replaces `e₂` or `e₁` by `e₁ + e₂`.

See more: S. Maloni, F. Palesi, S. P. Tan, *On the character variety of the four-holed sphere*, §2
Convention: the four boundary curves have the same trace, so there is only one constant `κ`; a multiple of a vector counts as the same slope, and the zero vector as `e₂`. -/
def traceRecursion (κ : R) : R → R → R → ℕ → ℕ → R
  | _, y, _, 0, _ => y
  | x, _, _, _ + 1, 0 => x
  | x, y, z, m + 1, n + 1 =>
    if n ≤ m then traceRecursion κ x (κ - x * y - z) y (m - n) (n + 1)
    else traceRecursion κ (κ - x * y - z) y x (m + 1) (n - m)
termination_by _ _ _ m n => m + n

/-- The **trace of a slope** on the four-holed sphere around a trivial tangle of two arcs.  The
group of the tangle is free on the meridians of the arcs.  Let these go to matrices `A` and `B` of
`SL₂(R)` with the same trace, whose square is `c`, and let `y` be the trace of `A * B`.  The curve
of slope `∞` bounds a disc between the arcs and has trace `2`, the slope `0` has trace `y`, and the
slopes `1` and `-1` have the trace `c - y` of `A * B⁻¹`.

See more: S. Maloni, F. Palesi, S. P. Tan, *On the character variety of the four-holed sphere*, §2
Convention: `v = (q, a)` stands for the slope `a / q`, a vector with a common factor for the slope of its primitive part and the zero vector for `∞`; the square `c` of the trace is given, as the trace itself does not enter. -/
def slopeTrace (c y : R) (v : ℤ × ℤ) : R :=
  traceRecursion (2 * c) y 2 (c - y) v.1.natAbs v.2.natAbs

end Published3.Farey
