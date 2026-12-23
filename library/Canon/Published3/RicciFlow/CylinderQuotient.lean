/-
Round cylinders of dimension three and their quotients by an involution.
-/
import Canon.Published3.RicciFlow.Neck

/-!
# Quotients of the round cylinder

A three-dimensional orientable `κ`-solution whose curvature is not positive is a shrinking round
cylinder, or the quotient of one by the antipodal involution.

* `Published3.RicciFlow.cylinderAntipode`: the antipodal involution of the round cylinder.
* `Published3.RicciFlow.IsCylinderQuotient g Q σ φ`: the map `φ` exhibits a Riemannian
  three-manifold as the quotient of the round cylinder by the involution `σ`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.RicciFlow

/-- The **antipodal involution** `(s, θ) ↦ (-s, -θ)` of the round cylinder `ℝ × S`, in the
coordinates of `roundCylinder`, where it is `y ↦ -|y|⁻² y`.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 9)
Convention: the cylinder is the space `E` without the origin; at the origin the value is 0. -/
noncomputable def cylinderAntipode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) : E :=
  -((‖y‖ ^ 2)⁻¹ • y)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `φ` exhibits the three-manifold `M` with the Riemannian metric `g` as the **quotient of
the round cylinder by the involution `σ`**, up to scale: it is a smooth map from the cylinder onto
`M` that pulls the metric `Q g` back to the metric of the cylinder, and it takes the same value at
two points exactly when they are equal or exchanged by `σ`. For `σ = id` it is an isometry, so that
`M` is itself a round cylinder `S² × ℝ`, of scalar curvature `Q`.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 9)
Convention: the cylinder is ℝ³ without the origin, with the metric roundCylinder of scalar curvature 1; what φ and σ do at the origin does not matter. -/
structure IsCylinderQuotient
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (Q : ℝ) (σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The fibres are the orbits of the involution. -/
  eq_iff : ∀ x ≠ 0, ∀ y ≠ 0, φ x = φ y ↔ y = x ∨ y = σ x
  /-- The map is a local isometry, up to scale. -/
  pullback_eq : ∀ y ≠ 0, Q • Riemannian.pullbackMetric g φ y = roundCylinder y
  /-- The map is surjective. -/
  surjOn : Set.SurjOn φ {0}ᶜ Set.univ
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ {0}ᶜ

end Published3.RicciFlow
