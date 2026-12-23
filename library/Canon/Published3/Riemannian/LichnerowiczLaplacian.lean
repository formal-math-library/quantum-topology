/-
The Lichnerowicz Laplacian of symmetric two-tensors in local coordinates.
-/
import Canon.Published3.Riemannian.RoughLaplacian
import Canon.Published3.Riemannian.TwoTensor

/-!
# The Lichnerowicz Laplacian

* `Published3.Riemannian.lichnerowiczLaplacian g S`: the Lichnerowicz Laplacian `Δ_L S` of a
  symmetric two-tensor for a Riemannian metric `g` written in coordinates.

Its value at the Ricci tensor, `ΔR_jk + 2 g^il R_ijk^m R_ml - 2 g^pq R_jp R_qk`, is the rate of
change of the Ricci tensor under the Ricci flow.
-/

namespace Published3.Riemannian

/-- The **Lichnerowicz Laplacian** `Δ_L S` of a symmetric two-tensor `S` for a metric `g` written in
coordinates: `Δ_L S = ΔS + 2 R(S) − Ric ∘ S − S ∘ Ric`, with the rough Laplacian `Δ`, the action
`R(S)_jk = g^il R_ijk^m S_ml` of the curvature tensor and the composition
`(S ∘ T)_jk = g^pq S_jp T_qk`.

Original citation: Chow, Knopf, The Ricci Flow.
See more: standard notion (Lichnerowicz Laplacian; Topping, Lectures on the Ricci flow, Proposition 2.3.7,
(2.3.7))
Convention: the sign is that of the analysts' Laplacian, opposite to the one with a positive operator, so that f g goes to (Δf) g; tensors that are not symmetric are given the value of the formula. -/
noncomputable def lichnerowiczLaplacian {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S : CovariantTensor n 2) : CovariantTensor n 2 := fun I y =>
  roughLaplacian (_root_.Riemannian.christoffel g) (inverseMetric g) S I y +
    2 * curvatureAction g S I y - composeTwoTensors g (ricciComponents g) S I y -
    composeTwoTensors g S (ricciComponents g) I y

end Published3.Riemannian
