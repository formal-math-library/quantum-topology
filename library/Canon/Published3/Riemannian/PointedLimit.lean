/-
Smooth limits of pointed Riemannian manifolds.
-/
import Canon.Geometry.Manifold.SmoothConvergence
import Canon.Published3.Riemannian.PullbackMetric
import Canon.Riemannian.Complete
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Limits of pointed Riemannian manifolds

A sequence of Riemannian manifolds with base points converges to a Riemannian manifold with a base
point, in the sense of Cheeger and Gromov, when every compact part of the limit is embedded in the
manifolds that are far in the sequence, and the metrics that the embeddings pull back converge to
that of the limit with all derivatives.

## Main definitions

* `Published3.Riemannian.IsPointedConvergence l g x h p φ`: the maps `φ i` are such embeddings.
* `Published3.Riemannian.IsPointedLimit l g x h p`: the pointed Riemannian manifold `(N, h, p)` is
  the limit of the `(M i, g i, x i)`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

variable {ι : Type*} {n : ℕ}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The maps `φ i` from the manifold `N` to the manifolds `M i` show that the pointed Riemannian
manifolds `(M i, g i, x i)` **converge smoothly** to `(N, h, p)` along the filter `l`. For all large
`i` the map `φ i` takes `p` to `x i`; every compact subset of `N` has, for all large `i`, an open
neighbourhood that `φ i` maps diffeomorphically onto an open subset of `M i`; and the metrics
`(φ i)^* (g i)`, in the charts of `N`, converge to `h` with the derivatives of every order,
uniformly on compact sets.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Definition 5.3 (after Hamilton, 1995); Cao, Zhu, Hamilton-Perelman's Proof of the Poincaré
Conjecture and the Geometrization Conjecture, arXiv:math/0612069; Topping, Lectures on the Ricci
flow, 7.1)
Convention: the maps are defined on all of `N`, but only their values on larger and larger compact sets matter; the sources have maps on the members of an exhaustion of `N` by open sets. For a sequence the filter is `atTop`. -/
structure IsPointedConvergence (l : Filter ι)
    (g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : M i => TangentSpace (𝓡 n) y)) (x : ∀ i, M i)
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N => TangentSpace (𝓡 n) y)) (p : N) (φ : ∀ i, N → M i) : Prop where
  /-- The base points correspond. -/
  apply_base : ∀ᶠ i in l, φ i p = x i
  /-- Near each compact set the maps are diffeomorphisms onto open sets: injective and local
  diffeomorphisms. -/
  exists_isOpen : ∀ K : Set N, IsCompact K → ∀ᶠ i in l, ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧
    Set.InjOn (φ i) U ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (φ i) U
  /-- The metrics converge with all derivatives. -/
  tendsto : ∀ y : N, Manifold.TendstoSmoothlyOn
    𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (fun i => pullbackMetric (g i) (φ i ∘ (chartAt (EuclideanSpace ℝ (Fin n)) y).symm))
    (pullbackMetric (F := EuclideanSpace ℝ (Fin n)) h (chartAt (EuclideanSpace ℝ (Fin n)) y).symm)
    l (chartAt (EuclideanSpace ℝ (Fin n)) y).target

/-- The pointed Riemannian manifold `(N, h, p)` is the **limit** of the pointed Riemannian manifolds
`(M i, g i, x i)` along the filter `l`, in the sense of Cheeger and Gromov: it is connected and
complete, and there are maps from `N` to the `M i` that show the smooth convergence.

See more: standard notion (Topping, Lectures on the Ricci flow, Definition 7.1.1 (after Hamilton, 1995))
Convention: the limit is complete, as is usual, so that it is unique up to isometries that preserve the base point; the manifolds `M i` need not be complete. -/
def IsPointedLimit (l : Filter ι)
    (g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : M i => TangentSpace (𝓡 n) y)) (x : ∀ i, M i)
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N => TangentSpace (𝓡 n) y)) (p : N) : Prop :=
  ConnectedSpace N ∧ _root_.Riemannian.IsComplete h ∧
    ∃ φ : ∀ i, N → M i, IsPointedConvergence l g x h p φ

end Published3.Riemannian
