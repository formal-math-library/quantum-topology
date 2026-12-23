import Canon.TangleGeneral.Generation.Proofs.Turn
import Canon.TangleGeneral.Labels.Proofs.Framed
import Canon.TangleGeneral.Labels.Proofs.NormalLine
import Canon.TangleGeneral.Labels.Proofs.Sides
import Canon.TangleGeneral.Slices.Proofs.Setting

/-!
# The labels of curves as paths of unit vectors

For curves the framings are paths of hyperplanes, hence paths of unit vectors to the upward one.
The labels of the slices of curves without horizontal tangents are those that start at one of the
two poles, the turns of horizontal points are those that start on the equator, and all of them
together are the labels over the base plane, which glue to a contractible space.

## Main definitions

* `TangleGeneral.Labels.slicedLabelsEquiv`: labels of slices of curves start at the poles.
* `TangleGeneral.Labels.turnEquiv`: turns start on the equator.
-/

open Metric Module unitInterval HigherTangle TangleGeneral.Generation TangleGeneral.PathsTo
open scoped RealInnerProductSpace

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable (r k : ℕ)

/-- The hyperplane orthogonal to the upward vector is the base plane. -/
theorem orthHyperplane_upward :
    orthHyperplane (finrank_curveSpace r k) (upward r k) = basePoint r k 1 :=
  eq_basePoint (toSubmodule_orthHyperplane_upward r k)

/-- The paths of planes to the base plane are the paths of unit vectors to the upward one. -/
def basePaths : PathsTo (basePoint r k 1) ≃ₜ PathsTo (upward r k) :=
  ((Homeomorph.setCongr (congrArg (fun P => {γ : C(I,
    RealGrassmannian (r + k) (EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1)))) | γ 1 = P})
      (orthHyperplane_upward r k).symm)).trans (normalPaths _ _).symm)

/-- The path of unit vectors of a path of planes is normal to it. -/
theorem orthHyperplane_basePaths (γ : PathsTo (basePoint r k 1)) (t : I) :
    orthHyperplane (finrank_curveSpace r k) ((basePaths r k γ).1 t) = γ.1 t :=
  orthHyperplane_normalLift _ (hyperplanePathEval (finrank_curveSpace r k) (upward r k))
    (fun δ => δ.2) _

/-- The hyperplane of the slices has only one plane of its dimension. -/
theorem eq_basePoint_slice
    (Q : RealGrassmannian (r + k) (EuclideanSpace ℝ (Fin r ⊕ Fin (k + 0)))) :
    Q = basePoint r k 0 := by
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff Q.2.1
    (basePoint r k 0).2.1).2 ?_)
  have htop : ∀ P : RealGrassmannian (r + k) (EuclideanSpace ℝ (Fin r ⊕ Fin (k + 0))),
      P.1.range = ⊤ := fun P => Submodule.eq_top_of_finrank_eq (P.2.2.trans (by simp))
  rw [htop, htop]

/-- Paths of unit vectors start at a pole exactly when their planes start at the base plane. -/
theorem start_mem_poles_iff (γ : PathsTo (basePoint r k 1)) :
    (basePaths r k γ).start ∈ ({upward r k, -upward r k} : Set _) ↔ γ.1 0 = basePoint r k 1 := by
  rw [← orthHyperplane_basePaths r k γ 0]
  exact (orthHyperplane_eq_iff _).symm.trans (by rw [orthHyperplane_upward]; rfl)

/-- The path of a label of a slice of a curve starts at the base plane. -/
theorem slicedLabel_apply_zero (z : Slices.SlicedLabel r k 0) :
    z.1.2 0 = basePoint r k 1 := by
  rw [z.2.1, eq_basePoint_slice r k z.1.1]
  exact Slices.includePlane_basePoint

/-- **The labels of the slices of curves are the paths starting at the poles.** -/
def slicedLabelsEquiv :
    Slices.SlicedLabel r k 0 ≃ₜ StartsAt (upward r k) {upward r k, -upward r k} :=
  Homeomorph.trans
    { toFun := fun z => (⟨⟨z.1.2, z.2.2⟩, slicedLabel_apply_zero r k z⟩ :
          {γ : PathsTo (basePoint r k 1) // γ.1 0 = basePoint r k 1})
      invFun := fun γ => ⟨(basePoint r k 0, γ.1.1),
        γ.2.trans Slices.includePlane_basePoint.symm, γ.1.2⟩
      left_inv := fun _ => Subtype.ext (Prod.ext (eq_basePoint_slice r k _).symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_const.prodMk
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
    ((basePaths r k).subtype fun γ => (start_mem_poles_iff r k γ).symm)

/-- Horizontal unit vectors are those on the equator of the upward one. -/
theorem mem_equator_upward (u : sphere (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) 1) :
    u ∈ Sides.equator (upward r k) ↔
      (u : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) (Sum.inr (Fin.last k)) = 0 := by
  change ⟪(upward r k : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))), (u : EuclideanSpace ℝ _)⟫ = 0 ↔ _
  simp [upward, EuclideanSpace.inner_single_left]

/-- **The turns are the paths starting on the equator.** -/
def turnEquiv : Turn r k ≃ₜ StartsAt (upward r k) (Sides.equator (upward r k)) where
  toFun γ := ⟨⟨γ.1, γ.2.2⟩, (mem_equator_upward r k _).2 γ.2.1⟩
  invFun γ := ⟨γ.1.1, (mem_equator_upward r k _).1 γ.2, γ.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

end TangleGeneral.Labels
