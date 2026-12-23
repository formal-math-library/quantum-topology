/-
The Levi-Civita covariant derivatives of covariant tensor fields in local coordinates.
-/
import Canon.Published3.Riemannian.TensorComponents
import Canon.Riemannian.Christoffel

/-!
# Covariant derivatives of tensors in local coordinates

A chart of a Riemannian manifold of dimension `n` turns a covariant tensor field into its
components, `Published3.Riemannian.CovariantTensor`, and the metric into a function `g` from `ℝⁿ`
to bilinear forms.

* `Published3.Riemannian.covariantDerivative g S`: the total covariant derivative `∇S` for the
  Levi-Civita connection of `g`, a covariant tensor with one more index, the first one, for the
  direction of differentiation.
* `Published3.Riemannian.iteratedCovariantDerivative g S k`: the `k`-th covariant derivative
  `∇ᵏS`.
-/

namespace Published3.Riemannian

variable {n m : ℕ}

/-- The **total covariant derivative** `∇S` of a covariant `m`-tensor field `S` for the Levi-Civita
connection of the metric `g`, in components:
`∇_a S_{i₁…iₘ} = ∂_a S_{i₁…iₘ} − ∑ₛ ∑ₖ Γᵏ_{a iₛ} S_{i₁…k…iₘ}`, with `k` in the place of `iₛ`. It is
a covariant tensor with `m + 1` indices `(a, i₁, …, iₘ)`.

See more: standard textbooks
Convention: the direction of differentiation is the first index; the metric is given in coordinates, as a function from ℝⁿ to bilinear forms, and the symbols are those of `Riemannian.christoffel`; derivatives are fderiv, hence 0 where a component is not differentiable. -/
noncomputable def covariantDerivative
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S : CovariantTensor n m) : CovariantTensor n (m + 1) := fun I y =>
  fderiv ℝ (S (Fin.tail I)) y (EuclideanSpace.single (I 0) 1) -
    ∑ s : Fin m, ∑ k : Fin n,
      _root_.Riemannian.christoffel g y (EuclideanSpace.single (I 0) 1)
          (EuclideanSpace.single (Fin.tail I s) 1) k *
        S (Function.update (Fin.tail I) s k) y

/-- The `k`-th **iterated covariant derivative** `∇ᵏS` of a covariant `m`-tensor field `S` for the
Levi-Civita connection of the metric `g`: the total covariant derivative applied `k` times. It has
the components `∇_{a₁} ⋯ ∇_{aₖ} S_{i₁…iₘ}`, with the indices in this order.

See more: standard textbooks
Convention: the index of the last differentiation comes first, so the first two indices of the second derivative `∇_a ∇_b S` are a and b in this order. -/
noncomputable def iteratedCovariantDerivative
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S : CovariantTensor n m) : (k : ℕ) → CovariantTensor n (m + k)
  | 0 => S
  | k + 1 => covariantDerivative g (iteratedCovariantDerivative g S k)

end Published3.Riemannian
