/-
The Ricci tensor in components, composition of two-tensors, and the action of the curvature tensor
on two-tensors.
-/
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Published3.Riemannian.InverseMetric
import Canon.Riemannian.Ricci

/-!
# Operations on covariant two-tensors

For a Riemannian metric `g` written in coordinates on `ℝⁿ`:

* `Published3.Riemannian.ricciComponents g`: the Ricci tensor `R_jk` as a covariant two-tensor.
* `Published3.Riemannian.composeTwoTensors g S T`: the composite `(S ∘ T)_jk = g^pq S_jp T_qk` of
  two covariant two-tensors; the square of the Ricci tensor is `Ric ∘ Ric`.
* `Published3.Riemannian.curvatureAction g S`: the action `g^il R_ijk^m S_ml` of the curvature
  tensor on a two-tensor.

The last two are the terms of order zero in the evolution equation of the Ricci tensor under the
Ricci flow.
-/

namespace Published3.Riemannian

variable {n : ℕ}

/-- The **Ricci tensor** of a metric `g` written in coordinates on `ℝⁿ`, as a covariant tensor field
with two indices: its components are `R_jk = Ric(e_j, e_k)`.

See more: standard notion (components of the Ricci tensor)
Convention: the sign is that of Riemannian.ricci, positive on spheres. -/
noncomputable def ricciComponents
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : CovariantTensor n 2 :=
  fun I y => _root_.Riemannian.ricci g y (EuclideanSpace.single (I 0) 1)
    (EuclideanSpace.single (I 1) 1)

/-- The **composite** `S ∘ T` of two covariant two-tensors for a metric `g` in coordinates:
`(S ∘ T)_jk = ∑ g^pq S_jp T_qk`. For symmetric tensors it corresponds to the composite of the
endomorphisms that `g` makes of `S` and `T`. The square of the Ricci tensor is `Ric ∘ Ric`, with the
components `g^pq R_jp R_qk`.

See more: standard notion (composition of two-tensors by means of the metric)
Convention: the second index of the first tensor is contracted with the first index of the second. -/
noncomputable def composeTwoTensors
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S T : CovariantTensor n 2) : CovariantTensor n 2 := fun I y =>
  ∑ p, ∑ q, inverseMetric g y p q * (S ![I 0, p] y * T ![q, I 1] y)

/-- The **action of the curvature tensor** on a covariant two-tensor `S`, for a metric `g` in
coordinates: the two-tensor with the components `∑ g^il R_ijk^m S_ml`, where
`R(e_i, e_j) e_k = ∑ₘ R_ijk^m e_m`. In an orthonormal basis it is
`(v, w) ↦ ∑ᵢ S(R(e_i, v) w, e_i)`; it carries the metric to the Ricci tensor.

Original citation: Besse, Einstein Manifolds.
See more: standard notion (Maity, On the stability of L^p-norms of Riemannian curvature at rank one symmetric
spaces, arXiv:1408.1989, Section 2: action of the curvature tensor on two-tensors)
Convention: R(X, Y) Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_W Z, W the bracket of X and Y, so that the metric goes to the Ricci tensor, which is positive on spheres. -/
noncomputable def curvatureAction
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S : CovariantTensor n 2) : CovariantTensor n 2 := fun I y =>
  ∑ i, ∑ l, inverseMetric g y i l * ∑ m,
    _root_.Riemannian.curvature g y (EuclideanSpace.single i 1) (EuclideanSpace.single (I 0) 1)
      (EuclideanSpace.single (I 1) 1) m * S ![m, l] y

end Published3.Riemannian
