import Canon.TangleGeneral.Generation.Proofs.OpenCurve.Jets
import Canon.TangleGeneral.Generation.Proofs.Members.Reading

/-!
# The jets of framed families of curves

In the tangle of a framed family of curves the curves parametrise the members, so a point is
horizontal exactly when the last velocity vanishes there, and the derivatives of the height along
a member are those of the last coordinate of its curve.

## Main results

* `TangleGeneral.Generation.Curve.isHorizontal_iff`: the horizontal points.
* `TangleGeneral.Generation.Curve.isCurveAt`: the parameter at a point.
-/

open Set Function Filter Module HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation.Curve

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l} (C : Curve k l)
  {x : Total 0 (k + 1) l}

/-- The parameter on the domain of all parameters is the parameter. -/
theorem coord_toOpenCurve (hx : x ∈ C.carrier I) :
    (C.toOpenCurve I).coord x.2 = C.coord (x.2.1, x.2.2.1) :=
  (congrArg (C.toOpenCurve I).coord
    (show x.2 = (C.path (C.coord (x.2.1, x.2.2.1), x.2.2.1), x.2.2) from Prod.ext hx.2 rfl)).trans
    ((C.toOpenCurve I).coord_path trivial)

/-- **A point is horizontal exactly when the last velocity vanishes there.** -/
theorem isHorizontal_iff (hI : C.IsPlaced I) (hx : x ∈ (C.tangle hI).M) :
    IsHorizontal (C.tangle hI).M x ↔
      C.velocity (C.coord (x.2.1, x.2.2.1), x.2.2.1) (Fin.last k) = 0 := by
  have h := (C.toOpenCurve I).isHorizontal_iff (C.isPlaced_toOpenCurve hI)
    (C.carrier_toOpenCurve.ge hx)
  rw [C.coord_toOpenCurve hx] at h
  rw [← C.fderiv_path]
  exact Iff.trans (iff_of_eq (congrArg (IsHorizontal · x) C.carrier_toOpenCurve.symm)) h

/-- The curve of a member through a point, with the point at time zero. -/
def parameterAt (x : Total 0 (k + 1) l) (t : ℝ) : Fin (k + 1) → ℝ :=
  C.path (C.coord (x.2.1, x.2.2.1) + t, x.2.2.1)

/-- **The curves are parameters of the members.** -/
theorem isCurveAt (hI : C.IsPlaced I) (hx : x ∈ (C.tangle hI).M) :
    IsCurveAt (C.tangle hI).M x (C.parameterAt x) := by
  have h := (C.toOpenCurve I).isCurveAt (C.isPlaced_toOpenCurve hI) (C.carrier_toOpenCurve.ge hx)
  have e : (C.toOpenCurve I).parameterAt x = C.parameterAt x := funext fun t ↦ by
    rw [OpenCurve.parameterAt, C.coord_toOpenCurve hx]
    rfl
  rw [e] at h
  exact (congrArg (IsCurveAt · x (C.parameterAt x)) (C.carrier_toOpenCurve (I := I))).mp h

/-- The derivatives of the height are those of the last coordinate of the curve. -/
theorem heightDeriv_parameterAt (j : ℕ) :
    heightDeriv (C.parameterAt x) j = iteratedDeriv j
      (fun t ↦ C.path (t, x.2.2.1) (Fin.last k)) (C.coord (x.2.1, x.2.2.1)) := by
  rw [heightDeriv]
  simp only [parameterAt]
  rw [iteratedDeriv_comp_const_add j (fun t ↦ C.path (t, x.2.2.1) (Fin.last k))
    (C.coord (x.2.1, x.2.2.1))]
  simp

end TangleGeneral.Generation.Curve
