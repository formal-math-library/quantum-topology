import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Bands

/-!
# The maps into a hole

The shrinking of the round pants and the shell over the sphere are positive smooth injective maps
into the unit ball about the centre of a hole; the second fills the shell of radii `1/4` and `1`.

## Main results

* `Canon.RoundPants.isOrientationPreserving_shrink`, `isOrientationPreserving_shellMap`;
* `Canon.RoundPants.range_shellMap`.
-/

noncomputable section

open Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open SphereCurves (sphere₂)

variable (c : ℝ)

theorem shrink_sub (v : EuclideanSpace ℝ (Fin 3)) :
    shrink c v - planePoint c 0 = (1 / 4 : ℝ) • v := by
  simp [shrink]

theorem norm_shrink_sub (v : EuclideanSpace ℝ (Fin 3)) :
    ‖shrink c v - planePoint c 0‖ = ‖v‖ / 4 := by
  rw [shrink_sub, norm_smul]
  norm_num
  ring

theorem injective_shrink : Injective (shrink c) := fun a b h ↦ by
  have := congrArg (· - planePoint c 0) h
  simp only [shrink_sub] at this
  exact smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0) this

theorem hasFDerivAt_shrink (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (shrink c) ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) v :=
  ((hasFDerivAt_id v).const_smul (1 / 4 : ℝ)).const_add _

/-- Shrinking preserves orientation. -/
theorem isOrientationPreserving_shrink :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (shrink c) :=
  fun v ↦ by
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos]
  show 0 < LinearMap.det (differential (𝓡 3) (𝓡 3) (shrink c) v).toLinearMap
  rw [differential, mfderiv_eq_fderiv, (hasFDerivAt_shrink c v).fderiv]
  simp [LinearMap.det_smul]

theorem contDiff_shellLog : ContDiff ℝ ∞ shellLog := by
  have := contDiff_step
  unfold shellLog
  fun_prop

theorem deriv_shellLog_pos (t : ℝ) : 0 < deriv shellLog t := by
  rw [(hasDerivAt_shellLog t).deriv]
  exact add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (deriv_step_nonneg t) (sub_nonneg.2 one_sixteenth_lt_log_four.le))

theorem shellLog_le_zero (t : Icc (0 : ℝ) 1) : shellLog t ≤ 0 :=
  Real.exp_le_one_iff.1 (shellRadius_mem t.2).2

/-- The shell is the radial collar of slope one read at the logarithm of the radius. -/
theorem shellMap_eq :
    shellMap c = RadialCollar.collarMap (planePoint c 0) 4 1 ∘
      Prod.map id fun t : Icc (0 : ℝ) 1 ↦ shellLog t := funext fun p ↦ by
  show planePoint c 0 + _ • _ = planePoint c 0 + RadialCollar.radius 4 1 (shellLog p.2) • _
  rw [RadialCollar.radius, collarProfile_of_le ((shellLog_le_zero p.2).trans (by norm_num)),
    show 4 * shellLog p.2 / 4 = shellLog p.2 by ring, one_mul]
  rfl

theorem norm_shellMap_sub (p : UnitSphere 2 × Icc (0 : ℝ) 1) :
    ‖shellMap c p - planePoint c 0‖ = shellRadius p.2 := by
  rw [shellMap, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]
  exact abs_of_pos (Real.exp_pos _)

theorem injective_shellMap : Injective (shellMap c) := by
  rw [shellMap_eq]
  exact (RadialCollar.injective_collarMap one_pos (by norm_num)).comp
    (Function.Injective.prodMap injective_id
      ((strictMono_of_deriv_pos deriv_shellLog_pos).injective.comp Subtype.val_injective))

/-- A radial collar running outwards is positive at every height below `1/16`. -/
theorem preservesOrientationAt_collarMap {a : ℝ} (ha : 0 < a) {y : UnitSphere 2} {s : ℝ}
    (hs : s < 1 / 16) :
    PreservesOrientationAt ((ManifoldOrientation.sphere 2).prod ManifoldOrientation.real)
      (standardOrientation 3) (RadialCollar.collarMap (planePoint c 0) 4 a) (y, s) := by
  have key : ∀ b : ℝ, 0 < b → PreservesOrientationAt
      ((ManifoldOrientation.sphere 2).prod ManifoldOrientation.real)
      (standardOrientation 3) (RadialCollar.collarMap (planePoint c 0) 4 b) (y, 0) := fun b hb ↦ by
    have h := RadialCollar.preservesOrientationAt_halfCollar (c := planePoint c 0) (σ := 4) hb
      (by norm_num) (y, 0)
    rw [if_pos (by norm_num)] at h
    have hj : IsOrientationPreserving
        ((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.halfSpace 1))
        ((ManifoldOrientation.sphere 2).prod ManifoldOrientation.real)
        (Prod.map id halfLineCoord) :=
      (isOrientationPreserving_id _).prodMap isOrientationPreserving_halfLineCoord
        mdifferentiable_id ((contMDiff_halfLineCoord (n := 1)).mdifferentiable one_ne_zero)
    have := PreservesOrientationAt.of_comp_right
      (f := Prod.map (id : UnitSphere 2 → UnitSphere 2) halfLineCoord)
      (g := RadialCollar.collarMap (planePoint c 0) 4 b) (x := (y, (0 : EuclideanHalfSpace 1)))
      (hj _) h
      ((RadialCollar.contMDiff_collarMap.mdifferentiable (by simp)) _)
      (mdifferentiableAt_id.prodMap
        ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero))
    simpa [halfLineCoord_zero] using this
  have hT : IsOrientationPreserving ((ManifoldOrientation.sphere 2).prod ManifoldOrientation.real)
      ((ManifoldOrientation.sphere 2).prod ManifoldOrientation.real)
      (Prod.map id fun u : ℝ ↦ u - s) :=
    (isOrientationPreserving_id _).prodMap
      (fun u ↦ preservesOrientationAt_line_of_deriv_pos (by simp)) mdifferentiable_id
      (differentiable_id.sub_const s).mdifferentiable
  have hkey : PreservesOrientationAt
      ((ManifoldOrientation.sphere 2).prod ManifoldOrientation.real) (standardOrientation 3)
      (RadialCollar.collarMap (planePoint c 0) 4 (a * Real.exp s) ∘
        Prod.map id fun u : ℝ ↦ u - s) (y, s) := by
    refine PreservesOrientationAt.comp ?_ (hT _)
      ((RadialCollar.contMDiff_collarMap.mdifferentiable (by simp)) _)
      (mdifferentiableAt_id.prodMap (differentiableAt_id.sub_const s).mdifferentiableAt)
    show PreservesOrientationAt _ _ _ (y, s - s)
    rw [sub_self]
    exact key _ (mul_pos ha (Real.exp_pos s))
  refine hkey.congr ?_
  have h₁ : ∀ᶠ q : UnitSphere 2 × ℝ in 𝓝 (y, s), q.2 < 1 / 16 ∧ q.2 - s < 1 / 16 :=
    (continuous_snd.continuousAt.eventually (Iio_mem_nhds hs)).and
      ((continuous_snd.sub continuous_const).continuousAt.eventually
        (Iio_mem_nhds (show s - s < 1 / 16 by norm_num)))
  filter_upwards [h₁] with q hq
  show planePoint c 0 + RadialCollar.radius 4 a q.2 • _ =
    planePoint c 0 + RadialCollar.radius 4 (a * Real.exp s) (q.2 - s) • _
  rw [RadialCollar.radius, RadialCollar.radius, collarProfile_of_le hq.1.le,
    collarProfile_of_le hq.2.le, mul_assoc, ← Real.exp_add]
  congr 3
  ring_nf

/-- The shell is positively oriented. -/
theorem isOrientationPreserving_shellMap :
    IsOrientationPreserving sphere₂.cylinderOrientation (standardOrientation 3) (shellMap c) :=
  fun p ↦ by
  have hg : IsOrientationPreserving (ManifoldOrientation.Icc 0 1) ManifoldOrientation.real
      (shellLog ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := fun t ↦
    (preservesOrientationAt_line_of_deriv_pos (deriv_shellLog_pos _)).comp
      (isOrientationPreserving_intervalVal t)
      ((contDiff_shellLog.differentiable (by simp)) _).mdifferentiableAt
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
  have hgd : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) (shellLog ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
    (contDiff_shellLog.contMDiff.comp contMDiff_subtypeVal_Icc).mdifferentiable (by simp)
  rw [shellMap_eq]
  refine PreservesOrientationAt.comp
    (preservesOrientationAt_collarMap c one_pos ((shellLog_le_zero p.2).trans_lt (by norm_num)))
    ((isOrientationPreserving_id _).prodMap hg mdifferentiable_id hgd p)
    ((RadialCollar.contMDiff_collarMap.mdifferentiable (by simp)) _)
    (mdifferentiableAt_id.prodMap (hgd p.2))

/-- The shell fills the points at distance between `1/4` and `1` from the centre. -/
theorem range_shellMap :
    range (shellMap c) = {v | ‖v - planePoint c 0‖ ∈ Icc (1 / 4 : ℝ) 1} := by
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    rw [mem_ofPred_eq, norm_shellMap_sub]
    exact shellRadius_mem p.2.2
  · intro hv
    have hpos : 0 < ‖v - planePoint c 0‖ := lt_of_lt_of_le (by norm_num) hv.1
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc (zero_le_one' ℝ)
      contDiff_shellLog.continuous.continuousOn
      (show Real.log ‖v - planePoint c 0‖ ∈ Icc (shellLog 0) (shellLog 1) by
        rw [show shellLog 0 = -Real.log 4 by simp [shellLog],
          show shellLog 1 = 0 by simp [shellLog]]
        refine ⟨?_, Real.log_nonpos hpos.le hv.2⟩
        rw [← Real.log_inv]
        exact Real.log_le_log (by norm_num) (by norm_num at hv ⊢; exact hv.1))
    refine ⟨(RadialCollar.direction (v - planePoint c 0), ⟨t, ht⟩), ?_⟩
    show planePoint c 0 + Real.exp (shellLog t) • _ = v
    rw [htv, Real.exp_log hpos, RadialCollar.coe_direction (norm_pos_iff.1 hpos),
      smul_inv_smul₀ hpos.ne', add_sub_cancel]

end Canon.RoundPants
