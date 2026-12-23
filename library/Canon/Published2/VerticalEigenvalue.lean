/-
The eigenvalues of the vertical generators of the elliptic Hall algebra on Macdonald functions.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Eigenvalues of the vertical generators of the elliptic Hall algebra

In the representation of Schiffmann and Vasserot on symmetric functions the generators `u_(0,k)` of
the elliptic Hall algebra are diagonal on the Macdonald functions. The eigenvalue is a power sum of
weights of the boxes of the partition.

## Main definitions

* `Published2.verticalEigenvalue q t μ k`: the eigenvalue of `u_(0,k)` on `P_μ`.
-/

namespace Published2

/-- The **eigenvalue of the generator `u_(0,k)`** of the elliptic Hall algebra, `k ≠ 0`, on the
Macdonald function `P_μ(q, t)`: the sum of the powers `(q^(-j) t^i)^k` over the boxes of `μ`, where
`i` and `j` are the numbers of the row and of the column, counted from `0`, with the sign of `k`.

See more: Schiffmann and Vasserot, The elliptic Hall algebra and the K-theory of the Hilbert scheme of `A²` (2013), Proposition 1.4
See more: morton-samuelson-homflypt-skein-algebra p.32
Convention: the page of Morton and Samuelson gives the eigenvalue of `v_(0,k)`, the multiple of `u_(0,k)` by `q^(-|k|) - 1`; its `q` and `t` are read as inverses, as in `EllipticHall.HallAlgebra.renormalisedU`. -/
def verticalEigenvalue {K : Type*} [Field K] (q t : K) (μ : YoungDiagram) (k : ℤ) : K :=
  (k.sign : K) * ∑ b ∈ μ.cells, (q⁻¹ ^ b.2 * t ^ b.1) ^ k

end Published2
