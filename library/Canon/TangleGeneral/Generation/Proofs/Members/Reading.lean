import Canon.TangleGeneral.Generation.Proofs.Members

/-!
# The turns of framed families of curves

In the tangles of a framed family of curves the unit normals of the framings are the turning
vectors scaled to unit length. So a point has horizontal tangent exactly when the last velocity
vanishes.

## Main results

* `TangleGeneral.Generation.Curve.tangentLift_tangle`: the unit normals.
* `TangleGeneral.Generation.Curve.horizontal_iff`: the horizontal points.
-/

open Set Function Module Metric HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

namespace Curve

variable (C : Curve k l) (hI : C.IsPlaced I)

/-- The time and parameters of the turning vector at a point of a member. -/
def arguments (q : MemberPoint (C.tangle hI) × unitInterval) :
    ℝ × ExtSimplex l × unitInterval :=
  (C.coord (fun i ↦ q.1.1.1 (Sum.inr i), q.1.1.2.1), q.1.1.2, q.2)

/-- The turning vector scaled to unit length. -/
def unitLine : C(MemberPoint (C.tangle hI) × unitInterval,
    sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1) where
  toFun q := ⟨‖boxVector (C.line (C.arguments hI q))‖⁻¹ • boxVector (C.line (C.arguments hI q)),
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (C.boxVector_line_ne_zero _))⟩
  continuous_toFun := by
    have h := C.continuous_lineAt.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd :
        Continuous fun q : MemberPoint (C.tangle hI) × unitInterval ↦ (q.1.1, q.2))
    exact ((h.norm.inv₀ fun q ↦ norm_ne_zero_iff.2 (C.boxVector_line_ne_zero _)).smul h).subtype_mk
      _

/-- **The unit normals of the tangles of curves are the turning vectors scaled.** -/
theorem tangentLift_tangle (p : MemberPoint (C.tangle hI)) (t : unitInterval) :
    tangentLift (C.tangle hI) (p, t) = C.unitLine hI (p, t) := by
  refine (DFunLike.congr_fun (eq_normalLift _ (framingPlanes (C.tangle hI))
    (framingPlanes_one (C.tangle hI)) (C.unitLine hI) (fun q ↦ ?_) fun a ↦ ?_) (p, t)).symm
  · refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
      (orthHyperplane (finrank_curveSpace 0 k) (C.unitLine hI q)).2.1
        (framingPlanes (C.tangle hI) q).2.1).2 ?_)
    refine (toSubmodule_orthHyperplane _ _).trans
      (Eq.trans ?_ (toSubmodule_normalPlane (C.boxVector_line_ne_zero (C.arguments hI q))).symm)
    change (ℝ ∙ (‖boxVector (C.line (C.arguments hI q))‖⁻¹ •
      boxVector (C.line (C.arguments hI q))))ᗮ = _
    rw [Submodule.span_singleton_smul_eq
      (Ne.isUnit (inv_ne_zero (norm_ne_zero_iff.2 (C.boxVector_line_ne_zero _))))]
  · have e : boxVector (Pi.single (Fin.last k) 1) = (upward 0 k).1 := by
      ext (i | i)
      · exact i.elim0
      · simp [upward, boxVector_inr, Pi.single_apply]
    refine Subtype.ext ?_
    change ‖boxVector (C.line (C.arguments hI (a, 1)))‖⁻¹ •
      boxVector (C.line (C.arguments hI (a, 1))) = _
    rw [arguments, C.line_one, e, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- **A point has horizontal tangent exactly when the last velocity vanishes.** -/
theorem horizontal_iff (p : MemberPoint (C.tangle hI)) :
    (∀ v ∈ tangentSpace (fibre (C.tangle hI).M p.1.2) p.1.1, v (Sum.inr (Fin.last k)) = 0) ↔
      C.velocity (C.coord (fun i ↦ p.1.1 (Sum.inr i), p.1.2.1), p.1.2.1) (Fin.last k) = 0 := by
  rw [show tangentSpace (fibre (C.tangle hI).M p.1.2) p.1.1 = _ from
    (C.fibre_isLocalEquation p.2).2]
  refine ⟨fun h ↦ h _ (Submodule.mem_span_singleton_self _), fun h v hv ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  simp [boxVector_inr, h]

end Curve

end TangleGeneral.Generation
