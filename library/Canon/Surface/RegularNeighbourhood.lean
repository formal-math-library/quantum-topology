/-
Regular neighbourhoods in surfaces.
-/
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Surface.Curve
import Canon.Topology.DeformationRetract
import Mathlib.Topology.Closure

/-!
# Regular neighbourhoods

## Main definition

* `Surface.IsRegularNeighbourhood N K`: `N` is a compact subsurface around `K`, in the interior of
  the surface, that deformation retracts onto `K`.
-/

open Function

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A subset `N` is a *regular neighbourhood* of the subset `K` in the interior of a surface:
`N` is compact, lies in the interior of the surface (near each of its points the ambient space is
homeomorphic to an open set of the plane), has `K` in its interior, is the closure of its
interior, is bounded by finitely many pairwise disjoint simple closed curves, and deformation
retracts onto `K`.

See more: standard textbooks
Convention: topological, for `K` in the interior of the surface, so that the boundary of `N` is its frontier; the ambient space need be a surface only near `N`, and neighbourhoods that reach the boundary of the surface are not counted. -/
def IsRegularNeighbourhood (N K : Set X) : Prop :=
  IsCompact N ∧ K ⊆ interior N ∧ closure (interior N) = N ∧
    (∃ (n : ℕ) (b : Fin n → Set X), (∀ i, IsSimpleClosedCurve (b i)) ∧
      Pairwise (Disjoint on b) ∧ frontier N = ⋃ i, b i) ∧
    Topology.IsDeformationRetract (Subtype.val ⁻¹' K : Set N) ∧ ∀ x ∈ N, IsPlanarAt x

end Surface
