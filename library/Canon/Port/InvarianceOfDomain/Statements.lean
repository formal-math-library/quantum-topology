import Canon.Geometry.Manifold.Topological
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary

/-!
# Invariance of domain for manifolds

A continuous injective map between spaces locally homeomorphic to `ℝⁿ` is open, and a continuous
injective image of an open subset of `ℝⁿ` in an `n`-manifold with boundary is open and lies in
the interior.
-/

namespace TopManifold

universe u v

/-- **Invariance of domain for manifolds without boundary.** If `X` and `M` are manifolds
without boundary modelled on `ℝⁿ`, in the sense that every point has an open neighbourhood
homeomorphic to an open subset of `ℝⁿ`, every continuous injective map from `X` to `M` is open.

Catalogue: qt-thm-w-port-isopenmap-of-injective-interior -/
theorem isOpenMap_of_injective_of_euclidean {n : ℕ} {X : Type u} {M : Type v}
    [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {g : X → M} (hg : Continuous g) (hinj : Function.Injective g) : IsOpenMap g :=
  sorry

/-- **Invariance of domain in manifolds with boundary.** The image of an open subset `U` of `ℝⁿ`
under a map that is continuous and injective on `U`, into an `n`-manifold with boundary, is open;
each of its points is an interior point, one with a Euclidean neighbourhood, and none of them is a
boundary point (for `n = 0` there is no boundary).

Catalogue: qt-thm-w-port-isopen-image-and-subset-manifoldinterior -/
theorem isOpen_image_and_interior_of_injOn {n : ℕ} {M : Type u} [TopologicalSpace M]
    (hM : IsTopologicalManifold n M) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → M} (hf : ContinuousOn f U) (hinj : Set.InjOn f U) :
    IsOpen (f '' U) ∧ f '' U ⊆ Topology.manifoldInterior n M ∧
      ∀ [NeZero n], Disjoint (f '' U) (boundary n M) :=
  sorry

end TopManifold
