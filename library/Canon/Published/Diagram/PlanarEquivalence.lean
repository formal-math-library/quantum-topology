/-
Planar equivalence of link diagrams.
-/
import Canon.Diagram.Plane

/-!
# Planar equivalence of link diagrams

Two plane diagrams are the same picture when a map of the plane to itself carries one onto the
other.  The map has to preserve the orientation of the plane, since a reflection would exchange
positive and negative crossings.

## Main definition

* `Published.Diagram.IsPlanarEquivalence D D' h`: the homeomorphism `h` of the plane preserves the
  orientation and carries the diagram `D` onto the diagram `D'`.
-/

namespace Published.Diagram

open _root_.Diagram

/-- A differentiable homeomorphism `h` of the plane is a **planar equivalence** from the diagram
`D` to the diagram `D'` if it preserves the orientation of the plane, its Jacobian determinant
being positive everywhere, and carries `D` onto `D'`: the curves of `D` go to the curves of `D'`,
in some order and each with its direction, and the overcrossings go to the overcrossings.

Thus for some bijection `σ` between the components and some orientation preserving changes of
parameter `φ i` of the circles, the curve `D' i` is `t ↦ h (D (σ i) (φ i t))`, and it passes over
at the parameter `t` exactly when `D (σ i)` does so at `φ i t`.  Here `φ i` is a map of the
parameter line that commutes with the shift by `2π` and has a positive derivative; it is smooth if
`h` is a diffeomorphism.

See more: sawollek-alexander-conway-polynomials p.3
See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21
Convention: one map `h` is recorded, not an isotopy from the identity to it; every orientation preserving diffeomorphism of the plane has one. Homeomorphisms with positive Jacobian determinant everywhere are allowed, diffeomorphisms being the main case. The curves are directed and not numbered. -/
def IsPlanarEquivalence {n : ℕ} (D D' : PlaneDiagram n)
    (h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) : Prop :=
  Differentiable ℝ h ∧ (∀ x, 0 < (fderiv ℝ h x).det) ∧
    ∃ (σ : Equiv.Perm (Fin n)) (φ : Fin n → ℝ → ℝ),
      (∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi ∧ 0 < deriv (φ i) t) ∧
      ∀ i t, h (D (σ i) (φ i t)) = D' i t ∧ (D.IsOver (σ i) (φ i t) ↔ D'.IsOver i t)

end Published.Diagram
