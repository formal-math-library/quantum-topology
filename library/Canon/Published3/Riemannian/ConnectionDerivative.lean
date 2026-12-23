/-
Covariant derivatives of covariant tensor fields for a connection given by its symbols.
-/
import Canon.Published3.Riemannian.CovariantTensor

/-!
# Covariant derivatives for an affine connection

An affine connection on an open subset of `ℝⁿ` is given by its connection symbols
`Γ : ℝⁿ → ℝⁿ → ℝⁿ → ℝⁿ`, with `∇_u w = D_u w + Γ(u, w)`. The Levi-Civita connection of a metric `g`
has the symbols `Riemannian.christoffel g`; other connections belong to no metric.

* `Published3.Riemannian.connectionDerivative Γ S`: the total covariant derivative of a covariant
  tensor field `S`, in components.
-/

namespace Published3.Riemannian

variable {n m : ℕ}

/-- The **total covariant derivative** `∇S` of a covariant `m`-tensor field `S` for the affine
connection with the symbols `Γ`, so that `∇_u w = D_u w + Γ(u, w)` for vector fields. In components
it is `∇_a S_{i₁…iₘ} = ∂_a S_{i₁…iₘ} − ∑ₛ ∑ₖ Γᵏ_{a iₛ} S_{i₁…k…iₘ}`, with `k` in the place of `iₛ`,
a covariant tensor with the `m + 1` indices `(a, i₁, …, iₘ)`.

See more: standard notion (covariant derivative of a tensor field for an affine connection)
Convention: the direction of differentiation is the first index, and also the first argument of the symbols after the point; the symbols are any function, of which only the values on the standard basis enter; derivatives are fderiv, 0 where a component is not differentiable. -/
noncomputable def connectionDerivative
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (S : CovariantTensor n m) : CovariantTensor n (m + 1) := fun I y =>
  fderiv ℝ (S (Fin.tail I)) y (EuclideanSpace.single (I 0) 1) -
    ∑ s : Fin m, ∑ k : Fin n,
      Γ y (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (Fin.tail I s) 1) k *
        S (Function.update (Fin.tail I) s k) y

end Published3.Riemannian
