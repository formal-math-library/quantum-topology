/-
The rough Laplacian of covariant tensor fields in local coordinates.
-/
import Canon.Published3.Riemannian.ConnectionDerivative
import Mathlib.Data.Matrix.Basic

/-!
# The rough Laplacian

The Laplacian of functions is the trace of the second covariant derivative, and the same trace of a
tensor field is its rough Laplacian.

* `Published3.Riemannian.roughLaplacian Γ H S`: the trace `∑ H^ab ∇_a ∇_b S` of the second covariant
  derivative of the covariant tensor field `S`, for the connection with the symbols `Γ`. For a
  metric `g` the rough Laplacian is `roughLaplacian (christoffel g) (inverseMetric g) S`.
-/

namespace Published3.Riemannian

/-- The **rough Laplacian**, or connection Laplacian, of a covariant `m`-tensor field `S`, in
components: `(ΔS)_{i₁…iₘ} = ∑ H^ab ∇_a ∇_b S_{i₁…iₘ}`, where `∇` is the connection with the symbols
`Γ` and `H^ab` is a field of symmetric matrices. For a Riemannian metric `g` these are its
Christoffel symbols and the inverse matrix `g^ab`, so that `ΔS = tr_g ∇²S`.

See more: standard notion (rough Laplacian of a tensor field)
Convention: the sign is that of analysis, so that for the Euclidean metric each component is replaced by the sum of its second partial derivatives; the connection and the contracting matrix are independent arguments, which allows a degenerate inverse metric. -/
noncomputable def roughLaplacian {n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (S : CovariantTensor n m) : CovariantTensor n m := fun I y =>
  ∑ a, ∑ b, H y a b *
    connectionDerivative Γ (connectionDerivative Γ S) (Fin.cons a (Fin.cons b I)) y

end Published3.Riemannian
