import Canon.TangleGeneral.Higher.Proofs.Birth.NormaliseFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraphZoom
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FramePath
import Canon.TangleGeneral.Higher.Proofs.Birth.TopBirthFrame
import Canon.TangleGeneral.Higher.Proofs.Meets.TailZooms
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkClass

/-!
# Zoomed ends of straight moves at the top axis

At the top axis the plane of a straight move is the span of its rows, so at the time one its form
is negative on the plane off the lifted dual vector of the last row.  Where a mark reads the plane
as the frame does, the covectors as the rows over factors, the product as the standard one and the
weighted slopes as the slopes times them, this mark is in the class of the births at that vector.
Scaling the coordinates carries all of it to the zoomed end: its plane, axis, form and product are
formulas.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.IsEndMark`: a mark read as by the frame.
* `TangleGeneral.Higher.StraightFrame.zoomedAxis`, `zoomedHessian`, `zoomedMetric`: **the data of
  the zoomed end.**

## Main results

* `TangleGeneral.Higher.StraightFrame.IsEndMark.isTopBirthMark_zoomed`: **the zoomed mark is in the
  class of the births**; `isTopMark_zoomed`: it is of the top index; `weightedDot_zoomed`: its
  product.
* `TangleGeneral.Higher.IsStraightFrame.zoomedHessian_neg`: **the form on the plane.**
-/

open Matrix Set Function HigherBord CobordismGeneral
open CobordismGeneral.Generation (Coord)
open CobordismLow.Sites (pairProfile)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ}

namespace StraightFrame

variable (F : StraightFrame k (n + 1) (n + 1) l) (ax : Fin (k + (n + 1)))
  (c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ) (u : Fin (l + 1) → ℝ)

/-- **A mark read on the plane as by the frame**, on lifts along a slope: the covectors are the rows
over factors, the product the standard one and the weighted rows with times of the matrices the
slopes times the factors. -/
structure IsEndMark {ι : Type*}
    (R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ)
    (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) (a₀ : ℝ)
    (e : Fin (n + 1 + 1) → ℝ) (w : Mark k (n + 1)) : Prop where
  /-- The factors are positive. -/
  factor_pos : ∀ b, 0 < e b
  /-- The covectors read the plane as the rows over the factors. -/
  covector : ∀ y, F.plane u y = y → ∀ b,
    w.1 b ⬝ᵥ (slopeLift ax a₀ *ᵥ y) = (e b)⁻¹ * (F.rows u *ᵥ F.read u y) b
  /-- The product reads it as the standard one. -/
  product : ∀ y y', F.plane u y = y → F.plane u y' = y' →
    weightedDot w.2.1 (slopeLift ax a₀ *ᵥ y) (slopeLift ax a₀ *ᵥ y') = F.read u y ⬝ᵥ F.read u y'
  /-- The weighted matrices read it as the slopes times the factors. -/
  slope : ∀ a y, F.plane u y = y → ∀ b : Fin (n + 1),
    (g a *ᵥ fun r ↦ Real.exp (w.2.2 r.castSucc / 2) * y r) (Fin.natAdd k b) =
      e b.succ * (R u a *ᵥ F.read u y) b.succ

/-- The coordinates at the zoomed end. -/
def zoomRead : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (F.read u).comp (scaleCoords fun r ↦ (c u r.castSucc)⁻¹)

/-- **The axis of the zoomed end**, with coordinate one. -/
def zoomedAxis (r : Fin (k + (n + 1))) : ℝ :=
  c u r.castSucc * F.endSpeed ax u r / c u ax.castSucc

/-- **The form of the zoomed end**, read on its plane. -/
def zoomedHessian : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ :=
  c u (Fin.last (k + (n + 1))) •
    ((F.zoomRead c u).toLinearMap.toMatrix'ᵀ * F.formAt 1 u *
      (F.zoomRead c u).toLinearMap.toMatrix')

/-- **The product of the zoomed end**, standard in its coordinates. -/
def zoomedMetric : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ :=
  (F.zoomRead c u).toLinearMap.toMatrix'ᵀ * (F.zoomRead c u).toLinearMap.toMatrix'

variable {F ax c u}

/-- The values of the form. -/
theorem dotProduct_zoomedHessian (x y : Fin (k + (n + 1)) → ℝ) :
    x ⬝ᵥ F.zoomedHessian c u *ᵥ y = c u (Fin.last (k + (n + 1))) *
      (F.zoomRead c u x ⬝ᵥ F.formAt 1 u *ᵥ F.zoomRead c u y) := by
  rw [zoomedHessian, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x, vecMul_transpose, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

/-- The values of the product. -/
theorem dotProduct_zoomedMetric (x y : Fin (k + (n + 1)) → ℝ) :
    x ⬝ᵥ F.zoomedMetric c u *ᵥ y = F.zoomRead c u x ⬝ᵥ F.zoomRead c u y := by
  rw [zoomedMetric, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose,
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

/-- The axis has coordinate one. -/
theorem zoomedAxis_apply_axis (hc : ∀ r, 0 < c u r)
    (hne : F.lift u (dualRow (F.rows u) (Fin.last (n + 1))) ax ≠ 0) :
    F.zoomedAxis ax c u ax = 1 := by
  rw [zoomedAxis, endSpeed, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne, mul_one,
    div_self (hc _).ne']

/-- Its coordinates are a multiple of the last dual vector. -/
theorem zoomRead_zoomedAxis (hc : ∀ r, 0 < c u r)
    (hrl : ∀ x, F.read u (F.lift u x) = x) :
    F.zoomRead c u (F.zoomedAxis ax c u) =
      ((c u ax.castSucc)⁻¹ * (F.lift u (dualRow (F.rows u) (Fin.last (n + 1))) ax)⁻¹) •
        dualRow (F.rows u) (Fin.last (n + 1)) := by
  have e : (fun r : Fin (k + (n + 1)) ↦ (c u r.castSucc)⁻¹) * F.zoomedAxis ax c u =
      (c u ax.castSucc)⁻¹ • F.endSpeed ax u := funext fun r ↦ by
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zoomedAxis]
    field_simp [(hc _).ne']
  rw [zoomRead, ContinuousLinearMap.comp_apply, scaleCoords_apply, e, map_smul, endSpeed, map_smul,
    hrl, smul_smul]

end StraightFrame

namespace IsStraightFrame

variable {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  {F : StraightFrame k (n + 1) (n + 1) l} (h : IsStraightFrame R F) {ax : Fin (k + (n + 1))}
  {c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ} (hc : ∀ u r, 0 < c u r)
include h

/-- At the time one the form is aligned with the dual vector of the last row. -/
theorem isAligned_formAt_one (u : Fin (l + 1) → ℝ) :
    IsAlignedBirthForm (F.rows u) (dualRow (F.rows u) (Fin.last (n + 1))) (F.formAt 1 u) ∧
      (∀ a, dualRow (F.rows u) (Fin.last (n + 1)) ∈ slopeCone (R u a) (F.rows u)) ∧
      ∀ a, IsSlopeForm (R u a) (F.rows u) (F.formAt 1 u) := by
  have hm := h.straightPath_mem 1 u
  rw [pieceClock_one (by norm_num), (straightPath_one 0 0 (F.rows u) (F.axis u) 0).1] at hm
  exact ⟨hm.2.1, hm.1, hm.2.2⟩

/-- The lifted dual vector is in the plane. -/
theorem plane_lift_dualRow (s : ExtSimplex l) :
    F.plane s.1 (F.lift s.1 (dualRow (F.rows s.1) (Fin.last (n + 1)))) =
      F.lift s.1 (dualRow (F.rows s.1) (Fin.last (n + 1))) :=
  h.span_mem s _

include hc

/-- **The axis of the zoomed end is in its plane.** -/
theorem zoomedPlane_zoomedAxis (s : ExtSimplex l) :
    zoomedPlane (fun w ↦ (c w)⁻¹) F.plane s.1 (F.zoomedAxis ax c s.1) =
      F.zoomedAxis ax c s.1 := by
  refine (zoomedPlane_eq_self_iff (fun w r ↦ inv_pos.2 (hc w r)) _ _).2 ?_
  rw [show (fun r ↦ (c s.1 r.castSucc)⁻¹ * F.zoomedAxis ax c s.1 r) =
      ((c s.1 ax.castSucc)⁻¹ * (F.lift s.1 (dualRow (F.rows s.1) (Fin.last (n + 1))) ax)⁻¹) •
        F.lift s.1 (dualRow (F.rows s.1) (Fin.last (n + 1))) from funext fun r ↦ by
    have := (hc s.1 r.castSucc).ne'
    simp [StraightFrame.zoomedAxis, StraightFrame.endSpeed]
    field_simp]
  rw [map_smul, h.plane_lift_dualRow]

omit hc in
/-- **The form is symmetric.** -/
theorem zoomedHessian_symm (u : Fin (l + 1) → ℝ) :
    (F.zoomedHessian c u)ᵀ = F.zoomedHessian c u := by
  simp [StraightFrame.zoomedHessian, transpose_mul, (h.isAligned_formAt_one u).1.symm,
    Matrix.mul_assoc]

/-- **It kills the axis.** -/
theorem zoomedHessian_axis (u : Fin (l + 1) → ℝ) :
    F.zoomedHessian c u *ᵥ F.zoomedAxis ax c u = 0 := by
  refine dotProduct_eq_zero _ fun x ↦ ?_
  rw [dotProduct_comm, StraightFrame.dotProduct_zoomedHessian,
    StraightFrame.zoomRead_zoomedAxis (hc u) (h.read_lift u), mulVec_smul,
    (h.isAligned_formAt_one u).1.kernel, smul_zero, dotProduct_zero, mul_zero]

/-- **It is negative on the plane off the axis.** -/
theorem zoomedHessian_neg (hne : ∀ u, F.lift u (dualRow (F.rows u) (Fin.last (n + 1))) ax ≠ 0)
    (s : ExtSimplex l) {y : Fin (k + (n + 1)) → ℝ}
    (hy : zoomedPlane (fun w ↦ (c w)⁻¹) F.plane s.1 y = y)
    (hoff : ∀ t : ℝ, y ≠ t • F.zoomedAxis ax c s.1) :
    y ⬝ᵥ F.zoomedHessian c s.1 *ᵥ y < 0 := by
  set v := dualRow (F.rows s.1) (Fin.last (n + 1))
  have hy' := (zoomedPlane_eq_self_iff (fun w r ↦ inv_pos.2 (hc w r)) _ _).1 hy
  set z := fun r : Fin (k + (n + 1)) ↦ (c s.1)⁻¹ r.castSucc * y r with hzdef
  have hz : F.zoomRead c s.1 y = F.read s.1 z := by
    simp only [StraightFrame.zoomRead, ContinuousLinearMap.comp_apply, scaleCoords_apply]
    rfl
  rw [StraightFrame.dotProduct_zoomedHessian, hz]
  refine mul_neg_of_pos_of_neg (hc _ _) ((h.isAligned_formAt_one s.1).1.neg_of_mem_span
    (rowProjection_mulVec_dualRow (h.isUnit_det s.1) _)
    (h.rowProjection_read (p := Fin.last (n + 1)) (by simp) (lt_irrefl _) s hy')
    fun t ht ↦ hoff (t * c s.1 ax.castSucc * F.lift s.1 v ax) ?_)
  have e : z = t • F.lift s.1 v := by
    rw [← map_smul, ← ht, h.lift_read]
  funext r
  have hr := congrFun e r
  have := hne s.1
  have := hc s.1 ax.castSucc
  have := hc s.1 r.castSucc
  simp only [hzdef, Pi.inv_apply, Pi.smul_apply, smul_eq_mul] at hr
  simp only [Pi.smul_apply, smul_eq_mul, StraightFrame.zoomedAxis, StraightFrame.endSpeed, v]
  field_simp at hr ⊢
  linear_combination hr

/-- **The data are smooth.** -/
theorem contDiff_zoomedEnd (hcs : ContDiff ℝ ∞ c)
    (hne : ∀ u, F.lift u (dualRow (F.rows u) (Fin.last (n + 1))) ax ≠ 0) :
    (∀ r, ContDiff ℝ ∞ fun u ↦ F.zoomedAxis ax c u r) ∧
      (∀ a b, ContDiff ℝ ∞ fun u ↦ F.zoomedHessian c u a b) ∧
        ∀ a b, ContDiff ℝ ∞ fun u ↦ F.zoomedMetric c u a b := by
  have hcr : ∀ r, ContDiff ℝ ∞ fun u ↦ c u r := contDiff_pi.1 hcs
  have hd : ContDiff ℝ ∞ fun u ↦ F.lift u (dualRow (F.rows u) (Fin.last (n + 1))) :=
    h.contDiff_lift.clm_apply (contDiff_pi.2 fun b ↦ contDiff_iff_contDiffAt.2 fun u ↦
      contDiffAt_dualRow (fun a b ↦ (h.contDiff_rows a b).contDiffAt) (h.isUnit_det u) _ b)
  have hA : ∀ a b, ContDiff ℝ ∞ fun u ↦ (F.zoomRead c u).toLinearMap.toMatrix' a b := fun a b ↦ by
    simp only [LinearMap.toMatrix'_apply, StraightFrame.zoomRead]
    exact (contDiff_apply ℝ ℝ a).comp (h.contDiff_read.clm_apply (contDiff_pi.2 fun r ↦ by
      show ContDiff ℝ ∞ fun u ↦ (scaleCoords (fun r ↦ (c u r.castSucc)⁻¹) _) r
      simp only [scaleCoords_apply, Pi.mul_apply]
      exact ((hcr r.castSucc).inv fun u ↦ (hc u _).ne').mul contDiff_const))
  have hF : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.formAt 1 u a b := fun a b ↦
    contDiff_iff_contDiffAt.2 fun u ↦ contDiffAt_straightPathForm
      h.contDiff_scale.contDiffAt h.contDiff_weight.contDiffAt contDiffAt_const contDiffAt_const
      (fun a b ↦ (h.contDiff_rows a b).contDiffAt) (fun a ↦ (h.contDiff_axis a).contDiffAt)
      (fun a b ↦ (h.contDiff_form a b).contDiffAt) (h.isUnit_det u) (h.axis_span u)
      (h.axis_dual u) (pieceClock_mem 1 _) a b
  refine ⟨fun r ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simp only [StraightFrame.zoomedAxis, StraightFrame.endSpeed, Pi.smul_apply, smul_eq_mul]
    exact ((hcr _).mul (((contDiff_pi.1 hd ax).inv hne).mul (contDiff_pi.1 hd r))).div (hcr _)
      fun u ↦ (hc u _).ne'
  · simp only [StraightFrame.zoomedHessian, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      transpose_apply]
    exact (hcr _).mul (ContDiff.sum fun d _ ↦
      (ContDiff.sum fun e _ ↦ (hA e a).mul (hF e d)).mul (hA d b))
  · simp only [StraightFrame.zoomedMetric, Matrix.mul_apply, transpose_apply]
    exact ContDiff.sum fun d _ ↦ (hA d a).mul (hA d b)

end IsStraightFrame

namespace StraightFrame.IsEndMark

variable {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  {F : StraightFrame k (n + 1) (n + 1) l} {ax : Fin (k + (n + 1))}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a₀ : ℝ}
  {e : Fin (n + 1 + 1) → ℝ} {w : Mark k (n + 1)} {s : ExtSimplex l}
  (hw : F.IsEndMark ax s.1 R g a₀ e w) (h : IsStraightFrame R F)
include hw h

/-- **With a matrix keeping the coordinates the last dual vector rises along the axis.** -/
theorem lift_dualRow_pos (hone : ∃ a, g a = 1) (hax : (ax : ℕ) + 1 = k + (n + 1)) :
    0 < F.lift s.1 (dualRow (F.rows s.1) (Fin.last (n + 1))) ax := by
  obtain ⟨a, ha⟩ := hone
  have e₁ := hw.slope a _ (h.plane_lift_dualRow s) (Fin.last n)
  rw [ha, one_mulVec, h.read_lift, Fin.succ_last,
    show Fin.natAdd k (Fin.last n) = ax from Fin.ext (by simp; omega)] at e₁
  refine pos_of_mul_pos_right ?_ (Real.exp_pos (w.2.2 ax.castSucc / 2)).le
  rw [e₁]
  exact mul_pos (hw.factor_pos _) ((h.isAligned_formAt_one s.1).2.1 a).2.1

variable {c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ} (hc : ∀ u r, 0 < c u r)
  {w' : Mark k (n + 1)} {a₁ : ℝ}
  (ha₁ : a₁ * c s.1 ax.castSucc = a₀ * c s.1 (Fin.last (k + (n + 1))))
include hc ha₁

omit hw h in
/-- The scalings of lifts along the slope. -/
theorem slopeLift_div (x : Fin (k + (n + 1)) → ℝ) :
    slopeLift ax a₁ *ᵥ x / c s.1 = slopeLift ax a₀ *ᵥ fun r ↦ (c s.1)⁻¹ r.castSucc * x r := by
  have hlast : ∀ (a : ℝ) (x : Fin (k + (n + 1)) → ℝ),
      (slopeLift ax a *ᵥ x) (Fin.last (k + (n + 1))) = a * x ax := fun a x ↦ by
    simp [slopeLift_mulVec, horizontalIncl, lastUnit]
  funext r
  induction r using Fin.lastCases with
  | last =>
    show (slopeLift ax a₁ *ᵥ x) (Fin.last (k + (n + 1))) / c s.1 (Fin.last (k + (n + 1))) =
      (slopeLift ax a₀ *ᵥ _) (Fin.last (k + (n + 1)))
    rw [hlast, hlast, Pi.inv_apply, div_eq_iff (hc s.1 _).ne']
    have := (hc s.1 ax.castSucc).ne'
    field_simp
    linear_combination (x ax) * ha₁
  | cast r =>
    simp [slopeLift_mulVec, horizontalIncl, lastUnit, Fin.castSucc_ne_last]
    field_simp [(hc s.1 r.castSucc).ne']

omit [Fintype ι] h in
/-- **The product of the zoomed mark** on the zoomed plane. -/
theorem weightedDot_zoomed (hprod : w'.2.1 = (w.scale (c s.1)).2.1) {x y : Fin (k + (n + 1)) → ℝ}
    (hx : zoomedPlane (fun v ↦ (c v)⁻¹) F.plane s.1 x = x)
    (hy : zoomedPlane (fun v ↦ (c v)⁻¹) F.plane s.1 y = y) :
    weightedDot w'.2.1 (slopeLift ax a₁ *ᵥ x) (slopeLift ax a₁ *ᵥ y) =
      x ⬝ᵥ F.zoomedMetric c s.1 *ᵥ y := by
  have hp := fun v r ↦ inv_pos.2 (hc v r)
  rw [hprod, show (w.scale (c s.1)).2.1 = w.2.1.scale (c s.1) from rfl,
    weightedDot_scale (hc s.1), slopeLift_div hc ha₁, slopeLift_div hc ha₁,
    hw.product (fun r ↦ (c s.1)⁻¹ r.castSucc * x r) (fun r ↦ (c s.1)⁻¹ r.castSucc * y r)
      ((zoomedPlane_eq_self_iff hp _ _).1 hx) ((zoomedPlane_eq_self_iff hp _ _).1 hy),
    dotProduct_zoomedMetric]
  simp only [zoomRead, ContinuousLinearMap.comp_apply, scaleCoords_apply]
  rfl

omit [Fintype ι] h in
/-- **The covectors of the zoomed mark read the plane as the rows over the factors**, on lifts
along the slope. -/
theorem covectorValues_zoomed_mulVec (hcov : w'.1 = (w.scale (c s.1)).1)
    {T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hplane : ∀ τ, zoomedPlane (fun v ↦ (c v)⁻¹) F.plane s.1 (T τ) = T τ) (τ : Coord (n + 2))
    (b : Fin (n + 1 + 1)) :
    (covectorValues w' ((LinearMap.toContinuousLinearMap (slopeLift ax a₁).mulVecLin).comp T) *ᵥ τ)
      b = (e b)⁻¹ * (F.rows s.1 *ᵥ F.zoomRead c s.1 (T τ)) b := by
  have hpl : F.plane s.1 (fun r ↦ (c s.1)⁻¹ r.castSucc * T τ r) =
      fun r ↦ (c s.1)⁻¹ r.castSucc * T τ r :=
    (zoomedPlane_eq_self_iff (fun u r ↦ inv_pos.2 (hc u r)) _ _).1 (hplane τ)
  rw [covectorValues_mulVec, hcov, show F.zoomRead c s.1 (T τ) =
      F.read s.1 fun r ↦ (c s.1)⁻¹ r.castSucc * T τ r by
    simp only [zoomRead, ContinuousLinearMap.comp_apply, scaleCoords_apply]; rfl,
    ← hw.covector _ hpl, ← slopeLift_div hc ha₁, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Mark.scale, div_mul_eq_mul_div, mul_div_assoc]

/-- **So they are independent on each chart of the zoomed plane.** -/
theorem isUnit_det_covectorValues_zoomed (hcov : w'.1 = (w.scale (c s.1)).1)
    {T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hT : Injective T)
    (hplane : ∀ τ, zoomedPlane (fun v ↦ (c v)⁻¹) F.plane s.1 (T τ) = T τ) :
    IsUnit (covectorValues w'
      ((LinearMap.toContinuousLinearMap (slopeLift ax a₁).mulVecLin).comp T)).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  refine fun τ τ' hττ ↦ sub_eq_zero.1 ?_
  have hB : F.rows s.1 *ᵥ F.zoomRead c s.1 (T (τ - τ')) = 0 := funext fun b ↦ by
    have e₁ := hw.covectorValues_zoomed_mulVec hc ha₁ hcov hplane (τ - τ') b
    rw [mulVec_sub, hττ, sub_self] at e₁
    exact (mul_eq_zero.1 e₁.symm).resolve_left (inv_ne_zero (hw.factor_pos b).ne')
  have hpl := (zoomedPlane_eq_self_iff (fun u r ↦ inv_pos.2 (hc u r)) _ _).1 (hplane (τ - τ'))
  simp only [zoomRead, ContinuousLinearMap.comp_apply, scaleCoords_apply] at hB
  have e' := congrArg (F.lift s.1) (eq_zero_of_mulVec_eq_zero
    (h.rowProjection_read (p := Fin.last (n + 1)) (by simp) (lt_irrefl _) s hpl) hB)
  rw [h.lift_read, map_zero] at e'
  exact hT ((funext fun r ↦ by simpa [(hc _ _).ne'] using congrFun e' r).trans (map_zero T).symm)

omit [Fintype ι] h ha₁ in
/-- **The weighted slopes of the zoomed mark** on the zoomed plane. -/
theorem weightedSlope_zoomed {ρ : ℝ}
    (hrec : ∀ r : Fin (k + (n + 1)), Real.exp (w'.2.2 r.castSucc / 2) * c s.1 r.castSucc =
      ρ * Real.exp (w.2.2 r.castSucc / 2))
    {T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hplane : ∀ τ, zoomedPlane (fun v ↦ (c v)⁻¹) F.plane s.1 (T τ) = T τ) (a : ι)
    (τ : Coord (n + 2)) (b : Fin (n + 1)) :
    (g a *ᵥ markFrame w' ((LinearMap.toContinuousLinearMap (slopeLift ax a₁).mulVecLin).comp T) τ)
        (Fin.natAdd k b) =
      ρ * (e b.succ * (R s.1 a *ᵥ F.zoomRead c s.1 (T τ)) b.succ) := by
  have e₁ : markFrame w' ((LinearMap.toContinuousLinearMap (slopeLift ax a₁).mulVecLin).comp T) τ =
      ρ • fun r : Fin (k + (n + 1)) ↦
        Real.exp (w.2.2 r.castSucc / 2) * ((c s.1)⁻¹ r.castSucc * T τ r) := funext fun r ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    rw [← mul_assoc, ← hrec r, mul_assoc, ← mul_assoc (c s.1 _), mul_inv_cancel₀ (hc _ _).ne',
      one_mul]
    simp [markFrame, horizontal, slopeLift_mulVec, horizontalIncl, lastUnit,
      Fin.castSucc_ne_last]
  have hpl : F.plane s.1 (fun r ↦ (c s.1)⁻¹ r.castSucc * T τ r) =
      fun r ↦ (c s.1)⁻¹ r.castSucc * T τ r :=
    (zoomedPlane_eq_self_iff (fun u r ↦ inv_pos.2 (hc u r)) _ _).1 (hplane τ)
  rw [e₁, mulVec_smul, Pi.smul_apply, smul_eq_mul, hw.slope a _ hpl b]
  simp only [zoomRead, ContinuousLinearMap.comp_apply, scaleCoords_apply]
  rfl

/-- **The zoomed mark is of the top index in the meet** in each chart of the zoomed plane, where
scaled weights multiply the scaled vectors by one factor. -/
theorem isTopMark_zoomed (hcov : w'.1 = (w.scale (c s.1)).1) {ρ : ℝ} (hρ : 0 < ρ)
    (hrec : ∀ r : Fin (k + (n + 1)), Real.exp (w'.2.2 r.castSucc / 2) * c s.1 r.castSucc =
      ρ * Real.exp (w.2.2 r.castSucc / 2))
    {T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hT : Injective T)
    (hplane : ∀ τ, zoomedPlane (fun v ↦ (c v)⁻¹) F.plane s.1 (T τ) = T τ) :
    IsTopMark g w' ((LinearMap.toContinuousLinearMap (slopeLift ax a₁).mulVecLin).comp T) := by
  set V := (LinearMap.toContinuousLinearMap (slopeLift ax a₁).mulVecLin).comp T with hV
  set B := F.rows s.1
  obtain ⟨hal, hcone, hS⟩ := h.isAligned_formAt_one s.1
  have hΓ : ∀ τ b, (covectorValues w' V *ᵥ τ) b =
      (e b)⁻¹ * (B *ᵥ F.zoomRead c s.1 (T τ)) b :=
    hw.covectorValues_zoomed_mulVec hc ha₁ hcov hplane
  have hU := hw.isUnit_det_covectorValues_zoomed h hc ha₁ hcov hT hplane
  refine ⟨hU.ne_zero, fun a τ hτ h₀ ↦ ?_⟩
  set x := F.zoomRead c s.1 (T τ) with hx
  have hx₀ : (B *ᵥ x) 0 = 0 :=
    (mul_eq_zero.1 ((hΓ τ 0).symm.trans h₀)).resolve_left (inv_ne_zero (hw.factor_pos 0).ne')
  have hxne : x ≠ 0 := fun e₀ ↦ hτ (mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 hU) (funext fun b ↦ by
      rw [hΓ, ← hx, e₀, mulVec_zero, mulVec_zero, Pi.zero_apply, mul_zero]))
  have hspan : rowProjection B *ᵥ x = x := by
    rw [hx, show F.zoomRead c s.1 (T τ) = F.read s.1 fun r ↦ (c s.1)⁻¹ r.castSucc * T τ r by
      simp only [zoomRead, ContinuousLinearMap.comp_apply, scaleCoords_apply]; rfl]
    exact h.rowProjection_read (p := Fin.last (n + 1)) (by simp) (lt_irrefl _) s
      ((zoomedPlane_eq_self_iff (fun u r ↦ inv_pos.2 (hc u r)) _ _).1 (hplane τ))
  have hpos := hS a x hxne (hal.nonpos
    (rowProjection_mulVec_dualRow (h.isUnit_det s.1) _) (ne_zero_of_mem_slopeCone (hcone a)) hspan)
  rw [dotProduct, Fin.sum_univ_succ, hx₀, mul_zero, zero_add] at hpos
  refine lt_of_lt_of_eq (mul_pos hρ hpos) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hw.weightedSlope_zoomed hc hrec hplane, hΓ, ← hx]
  have := (hw.factor_pos b.succ).ne'
  field_simp
  rfl

/-- **The zoomed mark is in the class of the births** in each chart of the zoomed plane whose last
direction is along the axis, where scaled weights multiply the scaled vectors by one factor. -/
theorem isTopBirthMark_zoomed (hcov : w'.1 = (w.scale (c s.1)).1)
    (hprod : w'.2.1 = (w.scale (c s.1)).2.1) {ρ : ℝ} (hρ : 0 < ρ)
    (hrec : ∀ r : Fin (k + (n + 1)), Real.exp (w'.2.2 r.castSucc / 2) * c s.1 r.castSucc =
      ρ * Real.exp (w.2.2 r.castSucc / 2))
    (hup : 0 < F.lift s.1 (dualRow (F.rows s.1) (Fin.last (n + 1))) ax)
    {T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hT : Injective T)
    (hplane : ∀ τ, zoomedPlane (fun v ↦ (c v)⁻¹) F.plane s.1 (T τ) = T τ) {d : ℝ} (hd : 0 < d)
    (haxis : T (Pi.single (Fin.last (n + 1)) 1) = d • F.zoomedAxis ax c s.1) :
    IsTopBirthMark g ((LinearMap.toContinuousLinearMap (slopeLift ax a₁).mulVecLin).comp T) w'
      := by
  set p := Fin.last (n + 1) with hp
  set V := (LinearMap.toContinuousLinearMap (slopeLift ax a₁).mulVecLin).comp T with hV
  set B := F.rows s.1
  have hB := h.isUnit_det s.1
  obtain ⟨-, hcone, -⟩ := h.isAligned_formAt_one s.1
  set v := dualRow B p
  have hspan : ∀ τ, rowProjection B *ᵥ F.zoomRead c s.1 (T τ) = F.zoomRead c s.1 (T τ) := fun τ ↦ by
    rw [show F.zoomRead c s.1 (T τ) = F.read s.1 fun r ↦ (c s.1)⁻¹ r.castSucc * T τ r by
      simp only [zoomRead, ContinuousLinearMap.comp_apply, scaleCoords_apply]; rfl]
    exact h.rowProjection_read (p := p) (by simp [p]) (lt_irrefl _) s
      ((zoomedPlane_eq_self_iff (fun u r ↦ inv_pos.2 (hc u r)) _ _).1 (hplane τ))
  have haxis' : ∃ m : ℝ, 0 < m ∧ F.zoomRead c s.1 (T (Pi.single p 1)) = m • v := by
    refine ⟨_, mul_pos hd (mul_pos (inv_pos.2 (hc s.1 ax.castSucc)) (inv_pos.2 hup)), ?_⟩
    rw [haxis, map_smul, zoomRead_zoomedAxis (hc _) (h.read_lift _), smul_smul]
  obtain ⟨m, hm, hmv⟩ := haxis'
  have hU : IsUnit (covectorValues w' V).det :=
    hw.isUnit_det_covectorValues_zoomed h hc ha₁ hcov hT hplane
  have hΓ : ∀ τ b, (covectorValues w' V *ᵥ τ) b =
      (e b)⁻¹ * (B *ᵥ F.zoomRead c s.1 (T τ)) b :=
    hw.covectorValues_zoomed_mulVec hc ha₁ hcov hplane
  refine ⟨hw.isTopMark_zoomed h hc ha₁ hcov hρ hrec hT hplane, ?_, fun a ↦ ?_⟩
  · -- the product
    set τ := (covectorValues w' V)⁻¹ *ᵥ Pi.single p 1
    have hτ : covectorValues w' V *ᵥ τ = Pi.single p 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
    have hx : F.zoomRead c s.1 (T τ) = e p • v := by
      refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (B := B)
        (by rw [mulVec_sub, hspan, mulVec_smul, rowProjection_mulVec_dualRow hB])
        (funext fun b ↦ ?_))
      have e₁ := (hΓ τ b).symm.trans (congrFun hτ b)
      rw [inv_mul_eq_iff_eq_mul₀ (hw.factor_pos b).ne'] at e₁
      rw [mulVec_sub, mulVec_smul, mulVec_dualRow hB, Pi.sub_apply, e₁, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      rcases eq_or_ne b p with rfl | hb
      · simp
      · rw [Pi.single_eq_of_ne hb]
        simp
    show 0 < weightedDot w'.2.1 (slopeLift ax a₁ *ᵥ T _) (slopeLift ax a₁ *ᵥ T _)
    rw [hw.weightedDot_zoomed hc ha₁ hprod (hplane _) (hplane _), dotProduct_zoomedMetric, hmv,
      hx, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_pos hm (mul_pos (hw.factor_pos p) (dualRow_self_pos hB _))
  · -- the rise
    rw [hw.weightedSlope_zoomed hc hrec hplane, hmv, mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Fin.succ_last]
    exact mul_pos hρ (mul_pos (hw.factor_pos _) (mul_pos hm (hcone a).2.1))

end StraightFrame.IsEndMark

end TangleGeneral.Higher

end
