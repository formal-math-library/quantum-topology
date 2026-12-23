/-
The eigenvalues of the braiding on the tensor square of a symmetric power.
-/
import Mathlib.Algebra.Ring.Units

/-!
# The eigenvalues of a fused braid

The fused braid exchanges two bundles of `k` strands, each bundle symmetrised.  On the tensor square
of the `k`-th symmetric power of the vector representation of `U_q(gl_N)` it is the R-matrix
followed by the exchange of the factors.  This tensor square has `k + 1` summands, one for each
Young diagram with two rows of lengths `k + l` and `k - l`, and the braid is a scalar on each of
them.

## Main definitions

* `Published2.FusedBraid.eigenvalue q k l`: the scalar on the summand `l`.
-/

namespace Published2.FusedBraid

/-- The **eigenvalue of the fused braid** on the summand `l` of the tensor square of the `k`-th
symmetric power, `(-1) ^ (k + l) q ^ (l (l + 1) - k)` for `l = 0, …, k`: the scalar by which the
R-matrix of `U_q(gl_N)` acts on the irreducible summand with the Young diagram `(k + l, k - l)`.

See more: crampe-d-andecy-fused-braids-centralisers p.23
Convention: normalised as in the source, where the braid of two single strands has the eigenvalues `q` and `-q⁻¹`; the R-matrix of `U_q(sl_N)` differs by a power of an `N`-th root of `q`. -/
def eigenvalue {R : Type*} [Ring R] (q : Rˣ) (k : ℕ) (l : Fin (k + 1)) : Rˣ :=
  (-1) ^ (k + (l : ℕ)) * q ^ ((l : ℤ) * (l + 1) - k)

end Published2.FusedBraid
