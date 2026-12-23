/-
The commutator of covariant derivatives in local coordinates.
-/
import Canon.Published3.Riemannian.CovariantTensor

/-!
# The commutator of covariant derivatives

* `Published3.Riemannian.covariantCommutator g S`: the difference `∇_a ∇_b S − ∇_b ∇_a S` of the
  second covariant derivatives of a covariant tensor field. The Ricci identity expresses it
  through the curvature tensor.
-/

namespace Published3.Riemannian

/-- The **commutator of covariant derivatives** of a covariant `m`-tensor field `S` for the
Levi-Civita connection of the metric `g`, in components: `∇_a ∇_b S_{i₁…iₘ} − ∇_b ∇_a S_{i₁…iₘ}`,
the second covariant derivative `∇²S` minus the same with its first two indices exchanged. It is a
covariant tensor with `m + 2` indices `(a, b, i₁, …, iₘ)`, and by the Ricci identity it depends on
`S` at the point alone: it is minus the sum of the `S_{i₁…iₘ}` in which one index is acted on by
the curvature operator of `∂_a` and `∂_b`.

Original citation: Lee, Introduction to Riemannian Manifolds.
See more: standard notion (Ricci identity; Topping, Lectures on the Ricci flow, Section 2.1, (2.1.2); Cao and
Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the Geometrization Conjecture,
arXiv:math/0612069)
Convention: ∇_a ∇_b S is the component of the second covariant derivative whose last direction of differentiation is a; it contains no derivative of the field ∂_b. -/
noncomputable def covariantCommutator {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S : CovariantTensor n m) : CovariantTensor n (m + 2) := fun I y =>
  iteratedCovariantDerivative g S 2 I y -
    iteratedCovariantDerivative g S 2 (I ∘ Equiv.swap 0 1) y

end Published3.Riemannian
