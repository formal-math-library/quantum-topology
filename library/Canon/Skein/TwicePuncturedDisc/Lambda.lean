/-
The numbers `λ_k` attached to the parameter of a skein module at a root of unity.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The numbers `λ_k`

In his study of the skein algebra of the twice-punctured disc at a root of unity, Lê fixes a
complex number `ξ` such that `ξ ^ 4` is a primitive `N`-th root of unity and writes `λ_k` for the
complex number `-(ξ ^ (2 k + 2) + ξ ^ (-2 k - 2))`, for every integer `k`.  For `k = 0` this is the
value `-(ξ² + ξ⁻²)` of a trivial framed knot in the skein module at `ξ`.

## Main definitions

* `Skein.TwicePuncturedDisc.lambda ξ k`: the complex number `λ_k`.
-/

namespace Skein.TwicePuncturedDisc

/-- The complex number `λ_k = -(ξ ^ (2 k + 2) + ξ ^ (-2 k - 2))` attached to a complex number `ξ`
and an integer `k`.

See more: le-roots-of-unity p.12
Convention: the definition is made for every complex number `ξ` and needs no root of unity; at `ξ = 0`, outside the source's domain, the powers are Mathlib's, with `0 ^ 0 = 1` and `0 ^ n = 0` for `n ≠ 0`. -/
noncomputable def lambda (ξ : ℂ) (k : ℤ) : ℂ :=
  -(ξ ^ (2 * k + 2) + ξ ^ (-2 * k - 2))

end Skein.TwicePuncturedDisc
