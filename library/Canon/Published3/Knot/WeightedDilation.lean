/-
Dilations of complex affine space with weights.
-/
import Mathlib.Data.Complex.Basic

/-!
# Weighted dilations

A complex number `c` acts on `ℂⁿ` with weights `w₁, …, wₙ` by multiplying the `i`-th coordinate by
`c ^ wᵢ`.  These maps preserve the zeros of every weighted homogeneous polynomial.  With the weights
`(q, p)` they preserve the curve `z₁ᵖ = z₂ᵠ`, whose link at the origin is the torus knot of type
`(p, q)`; with `(2, 3)` the curve `z₁³ = z₂²`, whose link is the trefoil.

## Main definitions

* `Published3.weightedDilation w c`: the dilation of `ℂⁿ` by `c` with the weights `w`.
-/

namespace Published3

/-- The **weighted dilation** by the complex number `c` with the weights `w₁, …, wₙ`: the map
`(z₁, …, zₙ) ↦ (c ^ w₁ z₁, …, c ^ wₙ zₙ)` of `ℂⁿ` to itself.

See more: aganagic-shakirov-knot-homology-refined p.32
See more: fang-zong-topological-recursion-conifold p.18
Convention: defined for any number of variables and any complex `c`; the first source takes two variables and `c` on the unit circle, the second three variables and `c` not zero. -/
def weightedDilation {n : ℕ} (w : Fin n → ℕ) (c : ℂ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => c ^ w i * z i

end Published3
