import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus
import Canon.Sutured.Basic

/-!
# `S¹ × S²` as a sutured manifold

The closed manifold `S¹ × S²`, charted over the half-space, with the empty decoration.

## Main definitions

* `Sutured.Test.closedReducible`: the sutured structure without sutures, tori or `R`.
-/

open scoped Manifold ContDiff
open Manifold Set

noncomputable section

namespace Sutured.Test

attribute [local instance] finrank_real_complex_fact'

/-- The coordinates `(t; s₀, s₁) ↦ (s₀, t, s₁)` of `S¹ × S²` over the half-space. -/
def circleSphereCoord : Fin 1 ⊕ Fin 2 ≃ Fin 3 :=
  finSumFinEquiv.trans (Equiv.swap 0 1)

theorem circleSphereCoord_inr_zero : circleSphereCoord (Sum.inr 0) = 0 := rfl

/-- The product `S¹ × S²`, charted over the half-space. -/
abbrev CircleSphere : Type :=
  EuclideanProdOverHalfSpace circleSphereCoord circleSphereCoord_inr_zero
    (Circle × OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The product orientation. -/
def circleSphereOrientation : Manifold.Orientation (𝓡∂ 3) CircleSphere :=
  EuclideanProdOverHalfSpace.orientation circleSphereCoord circleSphereCoord_inr_zero
    (Surface.circleOrientation.prod (OverHalfSpace.orientation 2 (sphereOrientation 2)))

/-- The empty decoration of `S¹ × S²`. -/
def closedReducible : SuturedManifold circleSphereOrientation where
  numAnnuli := 0
  collar i := i.elim0
  collar_isEmbedding i := i.elim0
  collar_subset i := i.elim0
  collar_disjoint i := i.elim0
  tori := ∅
  rPlus := ∅
  rMinus := ∅
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_empty
  isClosed_rMinus := isClosed_empty
  disjoint_rPlus_rMinus := disjoint_empty _
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar i := i.elim0
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    simp
  mem_rPlus_iff i := i.elim0
  mem_rMinus_iff i := i.elim0
  positive i := i.elim0

end Sutured.Test
