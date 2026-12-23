import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Topology.Homotopy.Basic

/-!
# Orientations of topological manifolds through local degree

A map of `ℝⁿ` preserves orientation at an isolated preimage of a value when it has local degree
one there. The degree is expressed by a homotopy of maps of small spheres, so that it applies to
homeomorphisms that need not be differentiable.
-/

namespace Canon

open Filter Topology Metric

variable {n : ℕ}

/-- The inclusion of the unit sphere in the punctured Euclidean space. -/
def sphereToPunctured (n : ℕ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) where
  toFun u := ⟨u, ne_of_mem_sphere u.2 one_ne_zero⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- `f` preserves orientation at `p` when it has local degree `+1` there: for every sufficiently
small radius `r > 0` the map `u ↦ f (p + r u) - f p` on the unit sphere is continuous, vanishes
nowhere, and is homotopic, among maps to `ℝⁿ` minus the origin, to the inclusion.


-/
def IsOrientationPreservingAt (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∃ F : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}),
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (F u : EuclideanSpace ℝ (Fin n)) = f (p + r • (u : EuclideanSpace ℝ (Fin n))) - f p) ∧
      F.Homotopic (sphereToPunctured n)

/-- An orientable topological `n`-manifold with boundary: its interior is covered by charts to
open subsets of `ℝⁿ` all of whose transition maps have local degree `+1` at every point of the
overlap.


-/
def IsOrientableManifold (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M] : Prop :=
  IsTopologicalManifoldWithBoundary n M ∧
    ∃ A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      (∀ x ∈ manifoldInterior n M, ∃ e ∈ A, x ∈ e.source) ∧
      ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
        IsOrientationPreservingAt (e' ∘ e.symm) (e x)

end Canon
