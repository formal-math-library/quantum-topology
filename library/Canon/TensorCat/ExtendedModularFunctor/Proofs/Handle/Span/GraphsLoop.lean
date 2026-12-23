/-
The loop through two halves of a handle as a graph without free ends.
-/
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.DGGPR.Proofs.Spanning.Compression.CircleChart
import Canon.Lemmas.CGP.GluingExists.CoreFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Places

/-!
# The graph of the loop

Cylinder coordinates about the axis of the standing circle, followed by the coordinates about the
loop, embed a neighbourhood of the circle in a thin tube of the loop.  The coloured circle
becomes the ribbon of the loop.

## Main definitions

* `BordismPresentation.ModularFunctor.loopTurn`: the cylinder coordinates as loop coordinates.
* `BordismPresentation.ModularFunctor.circleLoop`: the chart about the standing circle.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.exists_loopGraph`.
-/

open scoped Manifold ContDiff Topology Real
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold
open CGP.GluingExists (mfderiv_velocity)
open CGP.StandingUnknot (angleCurve circle circleDiagram velocity)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The cylinder coordinates `(θ, u, w)` as loop coordinates: the offsets scaled by `c`, the
angle to the height `2 θ / π`. -/
def loopTurn (c : ℝ) (v : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  loopCoord (c * v.2.1, c * v.2.2, 2 * v.1 / π)

/-- Near a point the angle about the axis is given by cylinder coordinates turned to it. -/
theorem eventually_coe_arg_eq_polarMap {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) :
    0 < (turnMap (planeCoord p).arg p).2.1 ∧ ∀ᶠ x in 𝓝 p,
      ((planeCoord x).arg : Real.Angle) =
          ((polarMap (planeCoord p).arg (turnMap (planeCoord p).arg x)).1 : ℝ) ∧
        (polarMap (planeCoord p).arg (turnMap (planeCoord p).arg x)).2 =
          (x.1 - 1 / 2, ‖planeCoord x‖ - 1 / 4) := by
  set α := (planeCoord p).arg
  have hrot : ∀ x, (⟨(turnMap α x).2.1, (turnMap α x).2.2⟩ : ℂ) =
      Complex.exp ((-α : ℝ) * Complex.I) * planeCoord x := fun x => by
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, turnMap, planeCoord] <;> ring
  have hpos : 0 < (turnMap α p).2.1 := by
    have e := congrArg Complex.re (hrot p)
    rw [← Complex.norm_mul_exp_arg_mul_I (planeCoord p), mul_left_comm, ← Complex.exp_add] at e
    have e' : ((-α : ℝ) : ℂ) * Complex.I + (α : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [e', Complex.exp_zero, mul_one, Complex.ofReal_re] at e
    exact lt_of_lt_of_eq (norm_pos_iff.2 (planeCoord_ne_zero hp)) e.symm
  refine ⟨hpos, ?_⟩
  filter_upwards [(isOpen_lt continuous_const
    (contDiff_turnMap α).continuous.snd.fst).mem_nhds hpos] with x hx
  set w : ℂ := ⟨(turnMap α x).2.1, (turnMap α x).2.2⟩ with hw
  have hx0 : planeCoord x ≠ 0 := fun e => hx.ne' (by
    have := congrArg Complex.re (hrot x)
    rwa [e, mul_zero] at this)
  have hlt := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx) : |w.arg| < π / 2)
  have hatan : Real.arctan (w.im / w.re) = w.arg := by
    rw [← Complex.tan_arg, Real.arctan_tan hlt.1 hlt.2]
  refine ⟨?_, Prod.ext rfl ?_⟩
  · show _ = ((α + Real.arctan (w.im / w.re) : ℝ) : Real.Angle)
    rw [hatan, Real.Angle.coe_add, hw, hrot,
      Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) hx0, Complex.arg_exp_mul_I,
      Real.Angle.coe_toIocMod, Real.Angle.coe_neg, add_neg_cancel_left]
  · show √((turnMap α x).2.1 ^ 2 + (turnMap α x).2.2 ^ 2) - 1 / 4 = _
    rw [show √((turnMap α x).2.1 ^ 2 + (turnMap α x).2.2 ^ 2) = ‖w‖ from
      (Complex.norm_eq_sqrt_sq_add_sq w).symm, hw, hrot, norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul]

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- A neighbourhood of the standing circle in the tube of the loop, scaled by `c`. -/
def circleLoop (X : SmoothModel S) {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
    {Z : BordismB Y.surface Y.surface} (a b : S.index) (q : X.surface.carrier × ℝ → B.carrier)
    (j₁ : (BordismB.reverse B).carrier → Z.carrier) (j₂ : B.carrier → Z.carrier) (c : ℝ)
    (p : ℝ × ℝ × ℝ) : Z.carrier :=
  loopLine X a b q j₁ j₂
    (loopTurn c ((planeCoord p).arg, p.1 - 1 / 2, ‖planeCoord p‖ - 1 / 4))

/-- Angles that differ by full turns give one point of the loop. -/
theorem loopLine_loopTurn_congr (c : ℝ) {θ θ' : ℝ} (h : (θ : Real.Angle) = θ') (v : ℝ × ℝ) :
    loopLine X a b q j₁ j₂ (loopTurn c (θ, v)) = loopLine X a b q j₁ j₂ (loopTurn c (θ', v)) := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  simp only [loopTurn, loopCoord_apply]
  rw [show 2 * θ / π = 2 * θ' / π + n * 4 by
    field_simp
    linear_combination 2 * hn, loopLine_add_period]

/-- The circle, moved along the first coordinate, follows the loop. -/
theorem circleLoop_angleCurve (c θ t : ℝ) :
    circleLoop X a b q j₁ j₂ c (angleCurve θ + (t, 0, 0)) =
      loopLine X a b q j₁ j₂ ((c * t) • (-Complex.I : ℂ), 2 * θ / π) := by
  have h : ((planeCoord (angleCurve θ + (t, 0, 0))).arg : Real.Angle) = θ := by
    rw [planeCoord_angleCurve, Complex.arg_real_mul _ (by norm_num), Circle.coe_exp,
      Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]
  rw [circleLoop, loopLine_loopTurn_congr c h, planeCoord_angleCurve, norm_mul, Complex.norm_real,
    Circle.norm_coe]
  refine congrArg _ ?_
  simp [loopTurn, loopCoord_apply, angleCurve, Complex.real_smul]
  ring

variable {r : ℝ}

/-- The offsets of the scaled coordinates stay within the radius. -/
theorem circleLoop_fst_mem (hr : 0 < r) {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) (θ : ℝ) :
    (loopTurn (4 * r) (θ, p.1 - 1 / 2, ‖planeCoord p‖ - 1 / 4)).1 ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff]
  refine (norm_loopCoord_le _).trans_lt ?_
  show |4 * r * (p.1 - 1 / 2)| + |4 * r * (‖planeCoord p‖ - 1 / 4)| < r
  rw [abs_mul (4 * r), abs_mul (4 * r), abs_of_pos (by positivity : 0 < 4 * r)]
  nlinarith [hp.1, hp.2]

variable (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

/-- The chart is smooth and oriented. -/
theorem IsHandleMap.circleLoop_spec (hr : 0 < r) (hr' : r ≤ 1 / 4) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ circleNhd) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (circleLoop X a b q j₁ j₂ (4 * r)) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt Z.orientation
        (circleLoop X a b q j₁ j₂ (4 * r)) p := by
  obtain ⟨hpos, hev⟩ := eventually_coe_arg_eq_polarMap hp
  set α := (planeCoord p).arg
  set K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => (4 * r * v.2.1, 4 * r * v.2.2, 2 * v.1 / π)
  set P := polarMap α ∘ turnMap α
  have he : circleLoop X a b q j₁ j₂ (4 * r) =ᶠ[𝓝 p]
      (loopLine X a b q j₁ j₂ ∘ loopCoord) ∘ (K ∘ P) := by
    filter_upwards [hev] with x hx
    refine (loopLine_loopTurn_congr (4 * r) hx.1 _).trans ?_
    rw [← hx.2]
    rfl
  have hball : (loopCoord (K (P p))).1 ∈ ball (0 : ℂ) (1 / 4) := by
    have h := circleLoop_fst_mem hr hp (P p).1
    rw [← hev.self_of_nhds.2] at h
    exact ball_subset_ball hr' h
  have hK : ContDiff ℝ ∞ K :=
    (contDiff_const.mul contDiff_snd.fst).prodMk ((contDiff_const.mul contDiff_snd.snd).prodMk
      ((contDiff_const.mul contDiff_fst).div_const _))
  have hKo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) K (P p) := by
    refine preservesAt_space_of_det3_pos ?_
    let X₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let Y₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let Z₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h : HasFDerivAt K _ (P p) := (Y₁.hasFDerivAt.const_mul (4 * r)).prodMk
      ((Z₁.hasFDerivAt.const_mul (4 * r)).prodMk
        ((X₁.hasFDerivAt.const_mul 2).mul_const π⁻¹))
    rw [h.fderiv]
    simp [RibbonGraphB.det3, X₁, Y₁, Z₁]
    positivity
  have hP : ContDiffAt ℝ ∞ P p :=
    (contDiffAt_polarMap α hpos).comp p (contDiff_turnMap α).contDiffAt
  have hPo := (preservesAt_polarMap α hpos).comp (preservesAt_turnMap α p)
    ((contDiffAt_polarMap α hpos).differentiableAt (by simp)).mdifferentiableAt
    ((contDiff_turnMap α).differentiable (by simp) p).mdifferentiableAt
  have hL : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (loopLine X a b q j₁ j₂ ∘ loopCoord)
      (K (P p)) :=
    (hq.regular_loopLine hg hball).contMDiffAt.comp _ ((tubeDiffeo (0, 0) 0
      (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0)).contMDiff _)
  refine ⟨(hL.comp p (hK.contDiffAt.comp p hP).contMDiffAt).congr_of_eventuallyEq he, ?_⟩
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ he.symm
  exact Manifold.Orientation.PreservesAt.comp (f := K ∘ P) (hq.preservesAt_loopCoord hg hball)
    (hKo.comp hPo (hK.differentiable (by simp) _).mdifferentiableAt
      (hP.differentiableAt (by simp)).mdifferentiableAt)
    (hL.mdifferentiableAt (by simp))
    ((hK.contDiffAt.comp p hP).differentiableAt (by simp)).mdifferentiableAt

/-- The chart is injective. -/
theorem IsHandleMap.injOn_circleLoop (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    InjOn (circleLoop X a b q j₁ j₂ (4 * r)) circleNhd := by
  intro p hp x hx e
  obtain ⟨e₁, n, e₂⟩ := (hq.loopLine_eq_iff hg
    (ball_subset_ball (by linarith) (circleLoop_fst_mem hr hp _))
    (ball_subset_ball (by linarith) (circleLoop_fst_mem hr hx _))).1 e
  simp only [loopTurn, loopCoord_apply] at e₁ e₂
  have e₃ := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) e₁
  have hre := congrArg Complex.re e₃
  have him := congrArg Complex.im e₃
  simp [hr.ne'] at hre him
  have harg : (planeCoord p).arg = (planeCoord x).arg := by
    rw [← Complex.arg_coe_angle_eq_iff, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    refine ⟨n, ?_⟩
    field_simp at e₂
    linarith
  have e₄ := Complex.ext_norm_arg him harg
  exact Prod.ext hre (Prod.ext (by simpa [planeCoord] using congrArg Complex.re e₄)
    (by simpa [planeCoord] using congrArg Complex.im e₄))

/-- The chart carries the velocity and the framing of the circle to those of the loop. -/
theorem IsHandleMap.mfderiv_circleLoop (hr : 0 < r) (hr' : r ≤ 1 / 4) (θ : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (circleLoop X a b q j₁ j₂ (4 * r)) (angleCurve θ)
      (velocity 0 (angleCurve θ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂) ((0 : ℂ), 2 * θ / π)
        ((0 : ℂ), 2 / π) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (circleLoop X a b q j₁ j₂ (4 * r)) (angleCurve θ)
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂) ((0 : ℂ), 2 * θ / π)
        ((4 * r) • (-Complex.I : ℂ), 0) := by
  have h0 : angleCurve θ + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = angleCurve θ := by
    rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero]
  have hd := ((hq.circleLoop_spec hg hr hr' (circle_subset_circleNhd
    (CGP.StandingUnknot.angleCurve_mem_circle θ))).1).mdifferentiableAt (n := ∞) (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂)
      ((0 : ℂ), 2 * θ / π) :=
    (hq.regular_loopLine hg (mem_ball_self (by norm_num))).mdifferentiableAt (by simp)
  have hline : ∀ (γ : ℝ → ℂ × ℝ) (v : ℂ × ℝ) (t : ℝ), γ t = ((0 : ℂ), 2 * θ / π) →
      HasDerivAt γ v t →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ γ) t 1 :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂) ((0 : ℂ), 2 * θ / π) v := by
    intro γ v t hγ hv
    rw [mfderiv_comp t (hγ.symm ▸ hL) hv.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hv.hasFDerivAt.fderiv]
    show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂) (γ t)
      (ContinuousLinearMap.toSpanSingleton ℝ v 1) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply_one, hγ]
  constructor
  · refine (mfderiv_velocity hd (CGP.StandingUnknot.hasDerivAt_angleCurve θ)).trans ?_
    rw [show circleLoop X a b q j₁ j₂ (4 * r) ∘ angleCurve =
        loopLine X a b q j₁ j₂ ∘ fun t : ℝ => ((0 : ℂ), 2 * t / π) from funext fun t => by
      have h := circleLoop_angleCurve (X := X) (a := a) (b := b) (q := q) (j₁ := j₁) (j₂ := j₂)
        (4 * r) t 0
      rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero, mul_zero, zero_smul] at h
      exact h]
    exact hline _ _ θ rfl ((hasDerivAt_const θ (0 : ℂ)).prodMk
      (by simpa using ((hasDerivAt_id θ).const_mul (2 : ℝ)).div_const π))
  · have hc : HasDerivAt (fun t : ℝ => angleCurve θ + (t, 0, 0))
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).const_add (angleCurve θ)
    refine (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (circleLoop X a b q j₁ j₂ (4 * r)) y
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1)))) h0.symm).trans ?_
    refine (mfderiv_velocity (by rw [h0]; exact hd) hc).trans ?_
    rw [show circleLoop X a b q j₁ j₂ (4 * r) ∘ (fun t : ℝ => angleCurve θ + (t, 0, 0)) =
        loopLine X a b q j₁ j₂ ∘ fun t : ℝ => ((4 * r * t) • (-Complex.I : ℂ), 2 * θ / π) from
      funext fun t => circleLoop_angleCurve _ θ t]
    exact hline _ _ 0 (by simp) (((by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 * r)) :
      HasDerivAt (fun t : ℝ => 4 * r * t) (4 * r) 0).smul_const (-Complex.I : ℂ)).prodMk
        (hasDerivAt_const 0 _))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The loop as a graph without free ends**, in the tube of any small radius. -/
theorem IsHandleMap.exists_loopGraph (l : T.index → C) (V : C) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∃ K : CobordismGraph (S := (Y.decorate l).unmarked) (S' := (Y.decorate l).unmarked) Z,
      K.figure = (rod (loopLine X a b q j₁ j₂) (Ico 0 4) V, ∅) ∧
        ∀ h, ∀ p ∈ K.nhd, ∃ w ∈ ball (0 : ℂ) r ×ˢ (univ : Set ℝ),
          K.chart h p = loopLine X a b q j₁ j₂ w := by
  let K : CobordismGraph (S := (Y.decorate l).unmarked) (S' := (Y.decorate l).unmarked) Z :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := circleDiagram V
      nhd := circleNhd
      chart := fun _ => circleLoop X a b q j₁ j₂ (4 * r)
      isOpen_nhd := isOpen_circleNhd
      support_subset_nhd := fun p hp =>
        circle_subset_circleNhd ((CGP.StandingUnknot.circleDiagram_support V).le hp.1)
      contMDiffOn_chart := fun _ p hp => (hq.circleLoop_spec hg hr hr' hp).1.contMDiffWithinAt
      injOn_chart := fun _ => hq.injOn_circleLoop hg hr hr'
      preservesAt_chart := fun _ p hp => (hq.circleLoop_spec hg hr hr' hp).2
      bottom_end := fun a ha => (notMem_empty a ha).elim
      marks_bottom := fun p hp => (notMem_empty p hp).elim
      top_end := fun a ha => (notMem_empty a ha).elim
      marks_top := fun p hp => (notMem_empty p hp).elim }
  have hne : circleNhd.Nonempty :=
    ⟨_, circle_subset_circleNhd (CGP.StandingUnknot.angleCurve_mem_circle 0)⟩
  set L : ℝ → (ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) := fun θ =>
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂) ((0 : ℂ), 2 * θ / π)
  have key : ∀ θ α β γ : ℝ, pushPoint (circleLoop X a b q j₁ j₂ (4 * r))
      (angleCurve θ, α • velocity 0 (angleCurve θ),
        β • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + γ • velocity 0 (angleCurve θ), V) =
      ⟨loopLine X a b q j₁ j₂ ((0 : ℂ), 2 * θ / π), L θ ((0 : ℂ), α * (2 / π)),
        L θ ((β * (4 * r)) • (-Complex.I : ℂ), γ * (2 / π)), V⟩ := by
    intro θ α β γ
    obtain ⟨h₁, h₂⟩ := hq.mfderiv_circleLoop hg hr hr' θ
    set D : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (circleLoop X a b q j₁ j₂ (4 * r)) (angleCurve θ)
    have h₁' : D (velocity 0 (angleCurve θ)) = L θ ((0 : ℂ), 2 / π) := h₁
    have h₂' : D ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = L θ ((4 * r) • (-Complex.I : ℂ), 0) := h₂
    have hp := circleLoop_angleCurve (X := X) (a := a) (b := b) (q := q) (j₁ := j₁) (j₂ := j₂)
      (4 * r) θ 0
    rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero, mul_zero, zero_smul] at hp
    refine figurePoint_ext hp ?_ ?_ _
    · show D (α • velocity 0 (angleCurve θ)) = _
      rw [map_smul, h₁', ← map_smul]
      simp
    · show D (β • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + γ • velocity 0 (angleCurve θ)) = _
      rw [map_add, map_smul, map_smul, h₁', h₂', ← map_smul, ← map_smul, ← map_add]
      simp [mul_assoc]
  refine ⟨K, Prod.ext (Set.ext fun z => ?_) (eq_empty_iff_forall_notMem.2 fun z hz => ?_),
    fun _ p hp => ⟨_, ⟨circleLoop_fst_mem hr hp _, mem_univ _⟩, rfl⟩⟩
  · refine (K.mem_figure_fst_iff z).trans ⟨?_, ?_⟩
    · rintro ⟨-, w, hw, -, rfl⟩
      obtain ⟨p, hp, α, hα, β, hβ, γ, rfl⟩ :=
        (congrArg Prod.fst (CGP.StandingUnknot.circleDiagram_figure V)).le hw
      obtain ⟨θ, hθ, rfl⟩ := CGP.StandingUnknot.exists_angle hp
      refine ⟨2 * θ / π, ⟨by have := hθ.1; positivity, ?_⟩, α * (2 / π), by positivity,
        β * (4 * r), by positivity, γ * (2 / π), key θ α β γ⟩
      rw [div_lt_iff₀ Real.pi_pos]
      linarith [hθ.2]
    · rintro ⟨u, hu, α, hα, β, hβ, γ, rfl⟩
      have hθ : 2 * (π * u / 2) / π = u := by field_simp
      refine ⟨hne, _, (congrArg Prod.fst (CGP.StandingUnknot.circleDiagram_figure V)).ge
        ⟨_, CGP.StandingUnknot.angleCurve_mem_circle (π * u / 2), α / (2 / π), by positivity,
          β / (4 * r), by positivity, γ / (2 / π), rfl⟩,
        CGP.StandingUnknot.circle_subset_openCube (CGP.StandingUnknot.angleCurve_mem_circle _),
        (key _ _ _ _).trans ?_⟩
      simp only [L]
      rw [hθ, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity),
        div_mul_cancel₀ _ (by positivity)]
      rfl
  · obtain ⟨-, w, ⟨c, rfl⟩, -⟩ := (K.mem_figure_snd_iff z).1 hz
    exact c.elim0

end BordismPresentation.ModularFunctor

end
