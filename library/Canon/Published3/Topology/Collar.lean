/-
Collars of subsets of topological spaces.
-/
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Collars

A subset `B` of a space `M`, such as the boundary of a manifold, is collared when it has an open
neighbourhood that is a product of `B` with a half-open interval in which `B` is the end.

## Main definitions

* `Published3.Collar B r`: the collars of width `r` of the subset `B`.
* `Published3.Collar.homeomorph`: a collar as a homeomorphism onto its image.
-/

open Set Topology

namespace Published3

variable {M : Type*} [TopologicalSpace M]

/-- A **collar** of width `r > 0` of the subset `B` of the space `M`, in the source the boundary of
a manifold or a union of components of it: a homeomorphism `Φ` from `B × [0, r)` onto an open subset
of `M` with `Φ (x, 0) = x` for every point `x` of `B`.

See more: fnop-foundations-four-manifolds p.14
Convention: the interval is half open, and the image is an open subset of the space; the restriction to a closed interval is then an embedding onto a neighbourhood of `B`. -/
structure Collar (B : Set M) (r : ℝ) where
  /-- The map from the product to the space. -/
  toFun : B × Ico 0 r → M
  /-- The width is positive. -/
  pos : 0 < r
  /-- The map is a homeomorphism onto an open subset. -/
  isOpenEmbedding : IsOpenEmbedding toFun
  /-- At height zero the map is the inclusion. -/
  apply_zero : ∀ x : B, toFun (x, ⟨0, le_rfl, pos⟩) = x

/-- A collar as a **homeomorphism onto its image**, by which the image is identified with the
product `B × [0, r)`.

See more: fnop-foundations-four-manifolds p.14
Convention: the interval is half open. -/
noncomputable def Collar.homeomorph {B : Set M} {r : ℝ} (Φ : Collar B r) :
    B × Ico 0 r ≃ₜ range Φ.toFun :=
  Φ.isOpenEmbedding.isEmbedding.toHomeomorph

end Published3
