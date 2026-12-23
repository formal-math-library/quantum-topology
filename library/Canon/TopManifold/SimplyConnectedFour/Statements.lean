/-
The topological classification of simply connected smooth four-manifolds.
-/
import Canon.Manifold.HomologyIntersectionForm
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.HomologySphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The theorems of Freedman and Boyer on smooth simply connected 4-manifolds

* `TopManifold.exists_homeomorph_of_simplyConnected_of_isometry`: the intersection form of a
  compact simply connected oriented smooth 4-manifold determines it up to homeomorphism, both
  when the manifold is closed and, relative to the boundary, when the boundary is an integral
  homology sphere.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

namespace TopManifold

/-- **The theorems of Freedman and Boyer for smooth manifolds.**  Both parts are about compact
simply connected oriented smooth 4-manifolds; each has an intersection form on `H₂( ; ℤ)`, and two
forms are isomorphic when a linear equivalence of the second homology groups carries one to the
other.

* If two such manifolds without boundary have isomorphic forms, some homeomorphism between them
  preserves orientation.
* Let the oriented boundaries of two such manifolds `X` and `Y` be the integral homology spheres
  `M` and `N`, embedded by `i` and `j`, and let `h : M ≃ₜ N` preserve orientation.  If the forms
  are isomorphic, some homeomorphism `f : X ≃ₜ Y` extends `h`, that is `f ∘ i = j ∘ h`.

Catalogue: qt-thm-w-step-simply-connected-four-manifolds -/
theorem exists_homeomorph_of_simplyConnected_of_isometry :
    (∀ (X Y : Type)
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
      [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SimplyConnectedSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y] [IsManifold (𝓡 4) ∞ Y]
      (oX : Manifold.Orientation (𝓡 4) X) (oY : Manifold.Orientation (𝓡 4) Y),
      (∃ P, Manifold.IsHomologyIntersectionForm oX (k := 2) P) ∧
        ∀ P Q, Manifold.IsHomologyIntersectionForm oX (k := 2) P →
          Manifold.IsHomologyIntersectionForm oY (k := 2) Q →
          ∀ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) ≃ₗ[ℤ]
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)),
            (∀ x y, Q (φ x) (φ y) = P x y) →
              ∃ f : X ≃ₜ Y, oX.HomeomorphPreserves oY f) ∧
    ∀ (X Y M N : Type)
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
      [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SimplyConnectedSpace Y]
      [ChartedSpace (EuclideanHalfSpace 4) Y] [IsManifold (𝓡∂ 4) ∞ Y]
      [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oX : Manifold.Orientation (𝓡∂ 4) X) (oY : Manifold.Orientation (𝓡∂ 4) Y)
      (oM : Manifold.Orientation (𝓡 3) M) (oN : Manifold.Orientation (𝓡 3) N)
      (i : M → X) (j : N → Y) (h : M ≃ₜ N),
      oM.IsBoundary i oX → oN.IsBoundary j oY →
        Manifold3.IsIntegralHomologySphere (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) N →
        oM.HomeomorphPreserves oN h →
      (∃ P, Manifold.IsHomologyIntersectionForm oX (k := 2) P) ∧
        ∀ P Q, Manifold.IsHomologyIntersectionForm oX (k := 2) P →
          Manifold.IsHomologyIntersectionForm oY (k := 2) Q →
          ∀ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) ≃ₗ[ℤ]
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)),
            (∀ x y, Q (φ x) (φ y) = P x y) →
              ∃ f : X ≃ₜ Y, ∀ m, f (i m) = j (h m) :=
  sorry

end TopManifold
