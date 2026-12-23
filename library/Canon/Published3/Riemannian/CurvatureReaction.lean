/-
The quadratic terms in the evolution equation of the curvature operator under the Ricci flow.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# The reaction terms of the curvature operator

Under the Ricci flow, in a moving orthonormal frame, the curvature operator satisfies
`∂_t Rm = Δ Rm + Rm² + Rm^♯`. This file defines the two quadratic terms for any four-tensor `T`,
given by its components `T ![i, j, k, l]` in a basis, with the indices contracted by a matrix `H`,
in the first place the inverse `g^{ij}` of a metric. The sign of the curvature tensor is that of
`R_{ijkl} = g(R(e_i, e_j) e_k, e_l)` with `R_{ijji}` positive on spheres.

## Main definitions

* `Published3.Riemannian.ricciContraction H T`: the Ricci contraction of `T` by `H`.
* `Published3.Riemannian.curvatureSquare H T`: the square `T²` of the curvature operator `T`.
* `Published3.Riemannian.curvatureSharp H T`: the Lie algebra square `T^♯`.
* `Published3.Riemannian.curvatureReaction H T`: the reaction term `T² + T^♯`.
-/

namespace Published3.Riemannian

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The **Ricci contraction** of the four-tensor `T` by the matrix `H`: the two-tensor with the
components `∑_{i,l} H^{il} T_{ijkl}`. For the curvature tensor `R_{ijkl}` of a metric and the
inverse `H^{il} = g^{il}` of the metric it is the Ricci tensor `R_{jk}`.

See more: standard notion (Ricci tensor as a contraction of the curvature tensor)
Convention: the first index is contracted with the last; for R_{ijkl} = g(R(e_i, e_j) e_k, e_l), with R_{ijji} positive on spheres, this makes the Ricci tensor of a sphere positive; H is any matrix, also a degenerate one. -/
def ricciContraction (H : Matrix ι ι R) (T : (Fin 4 → ι) → R) : Matrix ι ι R :=
  Matrix.of fun j k => ∑ i, ∑ l, H i l * T ![i, j, k, l]

/-- The **square** `T²` of a curvature operator `T`, in Hamilton's evolution equation
`∂_t Rm = Δ Rm + Rm² + Rm^♯`. As an operator on two-tensors, `T` is composed with itself, the
indices between the two factors being raised by the matrix `H`:
`(T²)_{ijkl} = ∑ T_{ijef} H^{ep} H^{fq} T_{qpkl}`.

Original citation: Hamilton, Four-manifolds with positive curvature operator.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Proposition 3.19 (after Hamilton, 1986))
Convention: the sign belongs to R_{ijkl} = g(R(e_i, e_j) e_k, e_l), with R_{ijji} positive on spheres, for which T² is again non-negative; all pairs (e, f) are summed, each bivector twice, as the evolution equation in components requires. -/
def curvatureSquare (H : Matrix ι ι R) (T : (Fin 4 → ι) → R) (I : Fin 4 → ι) : R :=
  ∑ e, ∑ f, ∑ p, ∑ q, H e p * H f q * (T ![I 0, I 1, e, f] * T ![q, p, I 2, I 3])

/-- The **Lie algebra square** `T^♯` of a curvature operator `T`, in Hamilton's evolution equation
`∂_t Rm = Δ Rm + Rm² + Rm^♯`. In components, with the indices contracted by the matrix `H`, it is
`(T^♯)_{ijkl} = 2 ∑ H^{ep} H^{fq} (T_{ielf} T_{jpkq} − T_{iekf} T_{jplq})`. If `T` is the sum of the
squares of bivectors `ψ_α`, then `T^♯` is the sum of the squares of the brackets `[ψ_α, ψ_β]`.

Original citation: Hamilton, Four-manifolds with positive curvature operator.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Proposition 3.19 (after Hamilton, 1986))
Convention: the sign belongs to R_{ijkl} = g(R(e_i, e_j) e_k, e_l), with R_{ijji} positive on spheres, for which the sharp of a non-negative operator is non-negative. -/
def curvatureSharp (H : Matrix ι ι R) (T : (Fin 4 → ι) → R) (I : Fin 4 → ι) : R :=
  2 * ∑ e, ∑ f, ∑ p, ∑ q, H e p * H f q *
    (T ![I 0, e, I 3, f] * T ![I 1, p, I 2, q] - T ![I 0, e, I 2, f] * T ![I 1, p, I 3, q])

/-- The **reaction term** `T² + T^♯` of a curvature operator `T`, the quadratic part of Hamilton's
evolution equation `∂_t Rm = Δ Rm + Rm² + Rm^♯` of the curvature operator under the Ricci flow.

Original citation: Hamilton, Four-manifolds with positive curvature operator.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Proposition 3.19 (after Hamilton, 1986))
Convention: the evolution equation with this term holds in a moving orthonormal frame; in fixed coordinates further terms with the Ricci tensor appear. -/
def curvatureReaction (H : Matrix ι ι R) (T : (Fin 4 → ι) → R) (I : Fin 4 → ι) : R :=
  curvatureSquare H T I + curvatureSharp H T I

end Published3.Riemannian
