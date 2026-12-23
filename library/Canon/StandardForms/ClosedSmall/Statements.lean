/-
Closed 3-manifolds without π₁-injective surfaces and their skein algebra at `A = -1`.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.TwoSided
import Canon.Skein.Module
import Canon.Surface.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Closed small manifolds

* `StandardForms.ClosedSmall.finite_skeinModule_closed_and_infinite_solidTorus`: a closed
  irreducible orientable 3-manifold without closed two-sided π₁-injective surfaces of positive
  genus has a skein algebra at `A = -1` of finite dimension; the solid torus has one of infinite
  dimension although it contains no such surface.

The skein algebra at `A = -1` is the complex vector space `Skein.SkeinModule o ℂ (-1)`; its
product plays no part in its dimension.
-/

open scoped Manifold ContDiff

namespace StandardForms.ClosedSmall

universe u v

/-- **Closed small manifolds.**  Let `M` be a compact connected smooth 3-manifold with empty
boundary, with an orientation `o`.  Suppose that `M` is irreducible and that none of its subsets
is a closed connected orientable surface of genus at least one which is two-sided and
π₁-injective in `M`.  Then the Kauffman bracket skein algebra of `M` over `ℂ` at `A = -1` is
finite-dimensional.

Moreover, let `V` be a solid torus, that is a compact smooth oriented 3-manifold with boundary
homeomorphic to `D² × S¹`.  Then its skein algebra over `ℂ` at `A = -1` is infinite-dimensional,
and yet no subset of `V`, two-sided or not, is a closed connected orientable surface of genus at
least one that is π₁-injective in `V`.

Catalogue: qt-thm-w-std-closed-small-manifolds
See more: bullock-characters p.17
Convention: skein algebra named by its underlying vector space; two-sided means topologically bicollared; a surface of genus ≥ 1 is a subset homeomorphic to a standard closed orientable surface: a two-sided one in orientable M is orientable, no closed non-orientable one embeds in a solid torus. -/
theorem finite_skeinModule_closed_and_infinite_solidTorus :
    (∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
        [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M),
        Manifold3.IsIrreducible M →
        (∀ (S : Set M) (g : ℕ), 1 ≤ g → Surface.IsOfType S g 0 0 → Manifold3.IsTwoSided S →
          ¬ Manifold3.IsPi1Injective S) →
        Module.Finite ℂ (Skein.SkeinModule o ℂ (-1))) ∧
      ∀ (V : Type v) [TopologicalSpace V] [T2Space V] [ChartedSpace (EuclideanHalfSpace 3) V]
        [IsManifold (𝓡∂ 3) ∞ V] [CompactSpace V] (o : Manifold.Orientation (𝓡∂ 3) V),
        Nonempty (V ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle) →
        ¬ Module.Finite ℂ (Skein.SkeinModule o ℂ (-1)) ∧
          ∀ (S : Set V) (g : ℕ), 1 ≤ g → Surface.IsOfType S g 0 0 →
            ¬ Manifold3.IsPi1Injective S :=
  sorry

end StandardForms.ClosedSmall
