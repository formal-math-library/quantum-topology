/-
The variation of the Christoffel symbols when the metric varies.
-/
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Published3.Riemannian.InverseMetric

/-!
# The variation of the Christoffel symbols

When a metric `g` varies in time with the velocity `h = ∂g/∂t`, its Christoffel symbols vary with a
velocity that is a tensor.

* `Published3.Riemannian.christoffelVariationLower g h`: the tensor
  `½ (∇_i h_jl + ∇_j h_il - ∇_l h_ij)`.
* `Published3.Riemannian.christoffelVariation g h`: the velocity of `Γ^k_ij`, the same tensor with
  the last index raised.

Under the Ricci flow `h = -2 Ric`, and the first tensor is `-(∇_i R_jl + ∇_j R_il - ∇_l R_ij)`.
-/

namespace Published3.Riemannian

variable {n : ℕ}

/-- The variation of the Christoffel symbols with the upper index lowered, for a metric `g` in
coordinates and the velocity `h` of the metric, a symmetric two-tensor: the three-tensor
`½ (∇_i h_jl + ∇_j h_il − ∇_l h_ij)` with the indices `(i, j, l)`. Under the Ricci flow the velocity
is `h = −2 Ric`, and this tensor is `−(∇_i R_jl + ∇_j R_il − ∇_l R_ij)`.

Original citation: Chow, Knopf, The Ricci Flow.
See more: standard notion (variation of the Levi-Civita connection; Topping, Lectures on the Ricci flow,
Proposition 2.3.1)
Convention: the lowered index is the last of the three. -/
noncomputable def christoffelVariationLower
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (h : CovariantTensor n 2) : CovariantTensor n 3 := fun I y =>
  (covariantDerivative g h ![I 0, I 1, I 2] y + covariantDerivative g h ![I 1, I 0, I 2] y -
    covariantDerivative g h ![I 2, I 0, I 1] y) / 2

/-- The **variation of the Christoffel symbols** of a metric `g` in coordinates that varies with the
velocity `h`: the derivative `∂Γ^k_ij/∂t = ½ ∑ g^kl (∇_i h_jl + ∇_j h_il − ∇_l h_ij)` at a point.

Original citation: Chow, Knopf, The Ricci Flow.
See more: standard notion (variation of the Levi-Civita connection; Topping, Lectures on the Ricci flow,
Proposition 2.3.1)
Convention: the arguments after the point are the upper index k and the two lower indices i and j. -/
noncomputable def christoffelVariation
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (h : CovariantTensor n 2) (y : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) : ℝ :=
  ∑ l, inverseMetric g y k l * christoffelVariationLower g h ![i, j, l] y

end Published3.Riemannian
