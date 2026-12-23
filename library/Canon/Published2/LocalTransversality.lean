/-
Locally transverse subsets of a space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Local transversality

Two submanifolds of a topological manifold are locally transverse when they appear as perpendicular
planes in a chart around every common point.

## Main definitions

* `Published2.IsLocallyTransverse k l S T`: the subsets `S` and `T`, of codimensions `k` and `l`,
  are locally transverse.
-/

namespace Published2

variable {X : Type*} [TopologicalSpace X]

/-- The subsets `S` and `T` of the space `X`, of codimensions `k` and `l`, are *locally transverse*:
around every common point there is a chart of `X`, with values in `ℝᵐ × ℝᵏ × ℝˡ` for some `m`, in
which they appear as perpendicular planes: `S` as `ℝᵐ × 0 × ℝˡ` and `T` as `ℝᵐ × ℝᵏ × 0`.

See more: fnop-foundations-four-manifolds p.81
Convention: no space is assumed to be a manifold here, and `S` and `T` may be disjoint; common points have charts onto open subsets of Euclidean space, so they are interior points of `X`. -/
def IsLocallyTransverse (k l : ℕ) (S T : Set X) : Prop :=
  ∀ p ∈ S ∩ T, ∃ (m : ℕ) (φ : OpenPartialHomeomorph X
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))),
    p ∈ φ.source ∧ ∀ q ∈ φ.source, (q ∈ S ↔ (φ q).2.1 = 0) ∧ (q ∈ T ↔ (φ q).2.2 = 0)

end Published2
