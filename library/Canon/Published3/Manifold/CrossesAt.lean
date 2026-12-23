/-
Curves that cross a hypersurface transversally.
-/
import Canon.Published2.Submanifold.SliceChart
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Transversal crossings

A curve crosses a hypersurface transversally where its velocity is not tangent to the hypersurface.

## Main definition

* `Published3.CrossesAt n S γ t`: at the parameter `t` the curve `γ` crosses the hypersurface `S`
  transversally.
-/

open Published2.Submanifold
open scoped Manifold ContDiff

namespace Published3

variable {M : Type*} [TopologicalSpace M]

/-- At the parameter `t` the curve `γ` **crosses the hypersurface** `S` of the smooth `n`-manifold
`M` transversally: `γ` is differentiable at `t`, the point `γ t` lies on `S`, and the velocity of
`γ` there is not tangent to `S`. The last condition is read in a slice chart `e` of `S` around
`γ t`, in which the vectors tangent to `S` are those whose first coordinate is zero.

Original citation: Guillemin, Pollack, Differential Topology.
See more: standard notion (Robbin, Salamon, Introduction to Differential Topology (14 August 2018), Definition
4.1.1) -/
def CrossesAt (n : ℕ) [NeZero n] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (S : Set M) (γ : ℝ → M) (t : ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t ∧ γ t ∈ S ∧
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsSliceChart e S {0} ∧
      γ t ∈ e.source ∧ deriv (fun s => e (γ s) 0) t ≠ 0

end Published3
