/-
What may be thrown away in a surgery on a three-manifold.
-/
import Canon.Published5.RicciSurgery.Capped
import Canon.Riemannian.SphericalSpaceForm
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# What is thrown away in a surgery

* `Published5.RicciSurgery.IsClosing φ`: a three-manifold is an open part of another one, closed
  with balls.
* `Published5.RicciSurgery.IsRemovable U`: closed in this way, the open part `U` of a three-manifold
  consists of spherical space forms, products of the two-sphere and the circle, and connected sums
  of two real projective spaces.
-/

open scoped Manifold ContDiff
open Metric Set TopologicalSpace

universe u

namespace Published5.RicciSurgery

open Riemannian

section

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- The three-manifold `N` is the open part `K` of the three-manifold `M`, closed with balls along
finitely many two-spheres. -/
def IsClosing {K : Opens M} (φ : K → N) : Prop :=
  ∃ (n : ℕ) (ρ : ℝ) (e : Fin n → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (c : Fin n → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))), IsCapped ρ e φ c

variable (M) in
/-- The three-manifold `M` is a spherical space form, the product of the two-sphere and the circle,
or the quotient of this product by the involution `(x, z) ↦ (-x, z⁻¹)`, which is the connected sum
of two real projective spaces. -/
def IsStandardPiece : Prop :=
  IsSphericalSpaceForm 3 M ∨
    ∃ π : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → M, Function.Surjective π ∧
      IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ π ∧
        (Function.Injective π ∨ ∀ p q, π p = π q ↔ q = p ∨ q = (-p.1, p.2⁻¹))

end

/-- The open part `U` of the three-manifold `M` may be thrown away in a surgery: closed with balls,
it consists of standard pieces, that is of spherical space forms, products of the two-sphere and
the circle, and connected sums of two real projective spaces.

See more: Bessières, Besson, Maillot (2011), Ricci flow on open 3-manifolds and positive scalar curvature, surgical solution
Convention: what is thrown away is not cut any further, so a connected sum of two of these pieces can only be thrown away in two surgeries. -/
def IsRemovable {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (U : Opens M) : Prop :=
  ∃ (D : Type u) (_ : TopologicalSpace D) (_ : T2Space D)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) D) (_ : IsManifold (𝓡 3) ∞ D) (ψ : U → D),
    IsClosing ψ ∧
      ∀ C : Opens D, IsClosed (C : Set D) → IsConnected (C : Set D) → IsStandardPiece C

end Published5.RicciSurgery
