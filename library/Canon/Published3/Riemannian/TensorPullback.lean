/-
The pull-back of a covariant tensor field by a map, in local coordinates.
-/
import Canon.Published3.Riemannian.CovariantTensor

/-!
# Pull-back of covariant tensors in local coordinates

A smooth map between two manifolds is, in coordinates, a map `τ : ℝⁿ → ℝᵖ`, and a covariant tensor
field on the second manifold is a family `S` of component functions on `ℝᵖ`.

* `Published3.Riemannian.tensorPullback τ S`: the components of the pull-back `τ^*S`, functions
  on `ℝⁿ`.
-/

namespace Published3.Riemannian

/-- The **pull-back** `τ^*S` of a covariant `m`-tensor field `S` by the map `τ`, in local
coordinates: `(τ^*S)_{i₁…iₘ}(y) = ∑ S_{j₁…jₘ}(τ(y)) ∂_{i₁}τ^{j₁}(y) ⋯ ∂_{iₘ}τ^{jₘ}(y)`, the sum over
all families `(j₁, …, jₘ)` of indices. It is the tensor field with
`(τ^*S)_y(v₁, …, vₘ) = S_{τ(y)}(dτ v₁, …, dτ vₘ)`.

See more: standard notion (pull-back of covariant tensor fields in coordinates)
Convention: the map is given in coordinates, as a function from ℝⁿ to ℝᵖ, with n and p independent; its partial derivatives are fderiv, hence 0 at a point where the map is not differentiable. -/
noncomputable def tensorPullback {n p m : ℕ}
    (τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (S : CovariantTensor p m) : CovariantTensor n m := fun I y =>
  ∑ J : Fin m → Fin p, S J (τ y) * ∏ s, fderiv ℝ τ y (EuclideanSpace.single (I s) 1) (J s)

end Published3.Riemannian
