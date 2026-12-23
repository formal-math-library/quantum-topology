import Mathlib.Algebra.Ring.GeomSum

/-!
# Complete homogeneous polynomials in two elements of a ring

`Soergel.hTwo k x y` is the complete homogeneous polynomial of degree `k - 1` in two elements, the
coefficient of the dot-sliding homotopies in the differential of the higher homotopies `u k`.
-/

namespace Soergel

variable {A : Type*} [Ring A]

/-- The complete homogeneous polynomial of degree `k - 1` in two commuting elements, the sum of
`x ^ p * y ^ (k - 1 - p)` over `p < k`; it is zero for `k = 0`.

See more: ghm-tautological-classes-symmetry p.19
Convention: indexed by `k`, one more than the degree: `hTwo k` is `h_{k-1}` of the source, and `hTwo 0 = 0`. -/
def hTwo (k : ℕ) (x y : A) : A :=
  ∑ p ∈ Finset.range k, x ^ p * y ^ (k - 1 - p)

end Soergel
