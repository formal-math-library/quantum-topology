import Canon.Published2.SuturedManifold.Parts
import Canon.TopManifold.Submanifold

/-!
# Product discs and product annuli

The surfaces along which a sutured manifold is most easily decomposed: discs that cross the sutures
twice, and annuli that run from one part of the boundary to the other.

## Main definitions

* `Published2.SuturedManifold.IsProductDisc γ D`: `D` is a product disc.
* `Published2.SuturedManifold.IsProductAnnulus γ A`: `A` is a product annulus.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : Sutured.SuturedManifold o)

/-- A **product disc** in a sutured manifold: a properly embedded disc that meets the sutures in
exactly two points and crosses them there, so that near each of the two points it has points in both
parts of the boundary, off the sutures.

See more: lackenby-certification-knottedness p.9
Convention: a surface is properly embedded when it is a locally flat proper submanifold; it is transverse to a suture at a point when it passes there from one side of the suture to the other. -/
def IsProductDisc (D : Set M) : Prop :=
  TopManifold.IsProperSubmanifold 3 2 D ∧ Nonempty (D ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
    (D ∩ sutures γ).encard = 2 ∧
      ∀ x ∈ D ∩ sutures γ, x ∈ closure (D ∩ (positivePart γ \ sutures γ)) ∧
        x ∈ closure (D ∩ (negativePart γ \ sutures γ))

/-- A **product annulus** in a sutured manifold: a properly embedded annulus that is disjoint from
the sutures and has one boundary circle in `R₋(M)` and the other in `R₊(M)`.

See more: lackenby-certification-knottedness p.9
Convention: a surface is properly embedded when it is a locally flat proper submanifold. -/
def IsProductAnnulus (A : Set M) : Prop :=
  TopManifold.IsProperSubmanifold 3 2 A ∧ Disjoint A (sutures γ) ∧
    ∃ h : Circle × unitInterval ≃ₜ A,
      (∀ z, (h (z, 0) : M) ∈ negativePart γ) ∧ ∀ z, (h (z, 1) : M) ∈ positivePart γ

end Published2.SuturedManifold
