import Canon.TangleGeneral.Generation.Proofs.OpenCurve
import Canon.TangleGeneral.Generation.Proofs.Turn

/-!
# The unit normals of the tangles of curves on open domains

In the tangles of a framed family of curves on an open domain the unit normals of the framings
which end at the upward vector are the turning vectors scaled to unit length.

## Main results

* `TangleGeneral.Generation.OpenCurve.tangentLift_tangle`: the unit normals.
-/

open Set Function Module Metric HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Generation.OpenCurve

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l} (C : OpenCurve I)
  (hI : C.IsPlaced)

/-- The turning vector at a point of a member at a time of the turn. -/
def lineOf (p : MemberPoint (C.tangle hI)) (t : unitInterval) : Fin (k + 1) → ℝ :=
  C.line (C.coord (fun i ↦ p.1.1 (Sum.inr i), p.1.2), p.1.2, t)

/-- **The unit normals are the turning vectors scaled.** -/
theorem tangentLift_tangle (p : MemberPoint (C.tangle hI)) (t : unitInterval) :
    (tangentLift (C.tangle hI) (p, t) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) =
      ‖boxVector (C.lineOf hI p t)‖⁻¹ • boxVector (C.lineOf hI p t) := by
  let U : C(MemberPoint (C.tangle hI) × unitInterval,
      sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1) :=
    ⟨fun q ↦ ⟨‖boxVector (C.lineOf hI q.1 q.2)‖⁻¹ • boxVector (C.lineOf hI q.1 q.2),
      mem_sphere_zero_iff_norm.2
        (norm_smul_inv_norm (C.boxVector_line_ne_zero (q := q.1.1) q.1.2 q.2))⟩,
      ((C.continuous_lineAt.norm.inv₀ fun q ↦ norm_ne_zero_iff.2
        (C.boxVector_line_ne_zero (q := q.1.1) q.1.2 q.2)).smul C.continuous_lineAt).subtype_mk _⟩
  have h := eq_normalLift (finrank_curveSpace 0 k) (framingPlanes (C.tangle hI))
    (framingPlanes_one (C.tangle hI)) U (fun q ↦ ?_) fun a ↦ ?_
  · exact (congrArg Subtype.val (DFunLike.congr_fun h (p, t))).symm
  · refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
      (orthHyperplane (finrank_curveSpace 0 k) (U q)).2.1
        (framingPlanes (C.tangle hI) q).2.1).2 ?_)
    refine (toSubmodule_orthHyperplane _ _).trans (Eq.trans ?_ (Curve.toSubmodule_normalPlane
      (C.boxVector_line_ne_zero (q := q.1.1) q.1.2 q.2)).symm)
    exact congrArg Submodule.orthogonal (Submodule.span_singleton_smul_eq (R := ℝ)
      (Ne.isUnit (inv_ne_zero (norm_ne_zero_iff.2
        (C.boxVector_line_ne_zero (q := q.1.1) q.1.2 q.2)))) (boxVector (C.lineOf hI q.1 q.2)))
  · have e : boxVector (Pi.single (Fin.last k) 1) = (upward 0 k).1 := by
      ext (i | i)
      · exact i.elim0
      · simp [upward, boxVector_inr, Pi.single_apply]
    refine Subtype.ext ?_
    change ‖boxVector (C.lineOf hI a 1)‖⁻¹ • boxVector (C.lineOf hI a 1) = _
    rw [lineOf, C.line_one _ _ (C.lineAt_mem (q := a.1) a.2), e, norm_eq_of_mem_sphere, inv_one,
      one_smul]

end TangleGeneral.Generation.OpenCurve
