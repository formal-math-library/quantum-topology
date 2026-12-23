/-
The four zeros of the fields on the holed shell.
-/
import Canon.Sutured.Models.HoledShell.Increase
import Canon.Sutured.Models.ShellSaddles

/-!
# The zeros of the fields on the holed shell

The poles of the middle sphere keep their coordinates from the shell.  Near the two poles of the
unit sphere about the centre of the chart the direction from the centre, with the logarithm of
the distance in place of the level, has the same equations, so the same coordinates serve.

## Main results

* `Sutured.HoledShell.isLowerSaddle_lowerPole`, `Sutured.HoledShell.isUpperSaddle_upperPole`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.HoledShell

open Shell (Space level axial dirCoord polePoint poleSource)

/-! ### Space with the logarithm of the norm in place of the level -/

/-- The point of the same direction whose level is the logarithm of the norm. -/
def logStretch (y : Space) : Space := (Real.sqrt (2 + Real.log ‖y‖) / ‖y‖) • y

/-- The point of the same direction whose norm is the exponential of the level. -/
def expShrink (x : Space) : Space := (Real.exp (level x) / ‖x‖) • x

/-- The coordinates near the unit sphere about the centre. -/
def collarBox : Set Space := {y | y ≠ 0 ∧ |Real.log ‖y‖| < 1 / 4}

theorem logStretch_facts {y : Space} (hy : y ∈ collarBox) :
    ‖logStretch y‖ = Real.sqrt (2 + Real.log ‖y‖) ∧ level (logStretch y) = Real.log ‖y‖ ∧
      ∀ i, dirCoord i (logStretch y) = y i / ‖y‖ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy.1
  have hl : 0 < 2 + Real.log ‖y‖ := by linarith [(abs_lt.1 hy.2).1]
  have hs := Real.sqrt_pos.2 hl
  have h : ‖logStretch y‖ = Real.sqrt (2 + Real.log ‖y‖) := by
    rw [logStretch, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hn),
      div_mul_cancel₀ _ hn.ne']
  refine ⟨h, by rw [level, h, Real.sq_sqrt hl.le]; ring, fun i => ?_⟩
  rw [dirCoord, h, logStretch, PiLp.smul_apply, smul_eq_mul]
  field_simp

theorem expShrink_facts {x : Space} (hx : |level x| < 1 / 4) :
    ‖expShrink x‖ = Real.exp (level x) ∧ expShrink x ∈ collarBox := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 (Shell.ne_zero_of_abs_level_lt (by linarith))
  have he := Real.exp_pos (level x)
  have h : ‖expShrink x‖ = Real.exp (level x) := by
    rw [expShrink, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos he hn),
      div_mul_cancel₀ _ hn.ne']
  exact ⟨h, norm_pos_iff.1 (h ▸ he), by rwa [h, Real.log_exp]⟩

/-- The passage from the logarithm of the norm to the level. -/
def stretchHomeomorph : OpenPartialHomeomorph Space Space where
  toFun := logStretch
  invFun := expShrink
  source := collarBox
  target := {x | |level x| < 1 / 4}
  map_source' _ hy := by rw [mem_ofPred_eq, (logStretch_facts hy).2.1]; exact hy.2
  map_target' _ hx := (expShrink_facts hx).2
  left_inv' y hy := by
    obtain ⟨h1, h2, -⟩ := logStretch_facts hy
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy.1
    have hs : 0 < Real.sqrt (2 + Real.log ‖y‖) :=
      Real.sqrt_pos.2 (by linarith [(abs_lt.1 hy.2).1])
    rw [expShrink, h2, h1, Real.exp_log hn, logStretch, smul_smul]
    convert one_smul ℝ y using 2
    field_simp
  right_inv' x hx := by
    obtain ⟨h1, -⟩ := expShrink_facts hx
    have hn : 0 < ‖x‖ := norm_pos_iff.2 (Shell.ne_zero_of_abs_level_lt (by linarith [hx.out]))
    have hs : Real.sqrt (2 + level x) = ‖x‖ := by
      rw [level, add_sub_cancel, Real.sqrt_sq hn.le]
    rw [logStretch, h1, Real.log_exp, hs, expShrink, smul_smul]
    convert one_smul ℝ x using 2
    have := Real.exp_pos (level x)
    field_simp
  open_source := by
    have : collarBox = {y : Space | y ≠ 0} ∩ (fun y : Space => |Real.log ‖y‖|) ⁻¹' Iio (1 / 4) :=
      rfl
    rw [this]
    exact ((continuous_norm.continuousOn.log fun y hy => norm_ne_zero_iff.2 hy).abs
      ).isOpen_inter_preimage isOpen_ne isOpen_Iio
  open_target := isOpen_lt Shell.contDiff_level.continuous.abs continuous_const
  continuousOn_toFun := fun y hy =>
    (((continuousAt_const.add (continuousAt_id.norm.log (norm_ne_zero_iff.2 hy.1))).sqrt).div
      continuousAt_id.norm (norm_ne_zero_iff.2 hy.1)).smul continuousAt_id |>.continuousWithinAt
  continuousOn_invFun := fun x hx =>
    ((Real.continuous_exp.continuousAt.comp Shell.contDiff_level.continuous.continuousAt).div
      continuousAt_id.norm (norm_ne_zero_iff.2 (Shell.ne_zero_of_abs_level_lt
        (x := x) (by linarith [hx.out])))).smul continuousAt_id |>.continuousWithinAt

theorem contDiffAt_logStretch {y : Space} (hy : y ∈ collarBox) :
    ContDiffAt ℝ ∞ logStretch y :=
  (((contDiffAt_const.add ((contDiffAt_norm ℝ hy.1).log (norm_ne_zero_iff.2 hy.1))).sqrt
    (by linarith [(abs_lt.1 hy.2).1] : 2 + Real.log ‖y‖ ≠ 0)).div (contDiffAt_norm ℝ hy.1)
      (norm_ne_zero_iff.2 hy.1)).smul contDiffAt_id

theorem contDiffAt_expShrink {x : Space} (hx : |level x| < 1 / 4) :
    ContDiffAt ℝ ∞ expShrink x :=
  have h0 := Shell.ne_zero_of_abs_level_lt (x := x) (by linarith)
  ((Real.contDiff_exp.contDiffAt.comp x Shell.contDiff_level.contDiffAt).div
    (contDiffAt_norm ℝ h0) (norm_ne_zero_iff.2 h0)).smul contDiffAt_id

/-- Near the poles of the unit sphere the central field becomes the field of the shell. -/
theorem fderiv_logStretch_centralField (P : Twists) {y : Space} (hy : y ∈ collarBox)
    (hp : 9 / 10 < |polar y|) :
    fderiv ℝ logStretch y (centralField P y) = Shell.ambientField 0 0 (logStretch y) := by
  obtain ⟨hn, hl, hd⟩ := logStretch_facts hy
  set c := fun t : ℝ => y + t • centralField P y
  have hc : HasDerivAt c (centralField P y) 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const (centralField P y)).const_add y
  have hc0 : c 0 = y := by simp [c]
  obtain ⟨hs, hdir⟩ := hasDerivWithinAt_central (P := P) (c := c) (t := 0) (s := univ)
    (by rw [hc0]; exact hc.hasDerivWithinAt) (by rw [hc0]; exact hy.1)
  have hnp : 0 < ‖y‖ := norm_pos_iff.2 hy.1
  have hle : ‖y‖ ≤ 8 / 5 := by
    have h := (Real.log_le_iff_le_exp hnp).1 (abs_lt.1 hy.2).2.le
    have := Real.exp_bound' (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hturn : turnSpeed y = ‖y‖ := by rw [turnSpeed, blend_of_le hle]; ring
  have hrad : radialSpeed P y = ‖y‖ * (Real.log ‖y‖ * Shell.push (polar y)) := by
    rw [radialSpeed_of_half_le P (by linarith), blend_of_le hle]; ring
  have hax : axial (logStretch y) = polar y := hd 2
  have hlev : Shell.levelRate 0 0 (logStretch y) = Real.log ‖y‖ * Shell.push (polar y) := by
    rw [Shell.levelRate, hl, hax, Shell.twistRate_eq_zero (by rw [hax]; linarith)]
    ring
  have h2 : 0 < 2 + Real.log ‖y‖ := by linarith [(abs_lt.1 hy.2).1]
  have hcomp : ∀ i, HasDerivAt
      (fun t => Real.sqrt (2 + Real.log ‖c t‖) * (c t i / ‖c t‖))
      (Shell.ambientField 0 0 (logStretch y) i) 0 := fun i => by
    have := ((((hasDerivWithinAt_univ.1 hs).log (by rw [hc0]; exact hnp.ne')).const_add 2).sqrt
      (by rw [hc0]; exact h2.ne')).mul (hasDerivWithinAt_univ.1 (hdir i))
    refine this.congr_deriv ?_
    simp only [hc0, hturn, hrad]
    rw [Shell.ambientField_apply, hlev, hn, hax, logStretch, PiLp.smul_apply, smul_eq_mul]
    have hsq := Real.sq_sqrt h2.le
    have hsp := Real.sqrt_pos.2 h2
    field_simp
    rw [hsq]
    ring
  have h1 : HasDerivAt (fun t => logStretch (c t)) (Shell.ambientField 0 0 (logStretch y)) 0 := by
    refine Sutured.Test.hasDerivAt_euclidean fun i => (hcomp i).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t => by
      simp only [logStretch, PiLp.smul_apply, smul_eq_mul]
      ring
  exact (((contDiffAt_logStretch hy).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hc hc0.symm).unique h1

/-! ### Zeros in the coordinates of the poles -/

/-- A point with coordinates near a pole of the shell, in which the field is that of the shell,
is a zero of the index read off from the affine change `A` of the rates. -/
theorem hasStandardZero_pole (P : Twists) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (Ψ : OpenPartialHomeomorph Space Space) (hΨ : ∀ x ∈ Ψ.source, ContDiffAt ℝ ∞ Ψ x)
    (hΨ' : ∀ z ∈ Ψ.target, ContDiffAt ℝ ∞ Ψ.symm z)
    (hin : ∀ x ∈ Ψ.source, 0 < gauge x ∧ Ψ x ∈ poleSource σ)
    (hfield : ∀ x ∈ Ψ.source, fderiv ℝ Ψ x (spaceField P x) = Shell.ambientField 0 0 (Ψ x))
    (p : HoledShell) (hp : p.val ∈ Ψ.source) (hp0 : Ψ p.val = polePoint σ)
    (A : Space ≃L[ℝ] Space) (k : ℕ) (shift : Space)
    (hshift : ∀ y ∈ Shell.poleTarget, 0 < (A y + shift) 0)
    (hA : ∀ y : Space, A !₂[-σ * y 0, -σ * y 1, σ * y 2] =
      WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * A y i) :
    HasStandardZero (field P) p k := by
  let T : Space ≃ₜ Space := A.toHomeomorph.trans (Homeomorph.addRight shift)
  let e : OpenPartialHomeomorph Space Space :=
    (Ψ.trans (Shell.polePartialHomeomorph σ hσ)).trans T.toOpenPartialHomeomorph
  have hes : e.source = Ψ.source := by
    ext x
    refine ⟨fun h => h.1.1, fun h => ⟨⟨h, (hin x h).2⟩, mem_univ _⟩⟩
  have hev : ∀ x, e x = A (Shell.poleCoord σ (Ψ x)) + shift := fun x => rfl
  have hG : ∀ x ∈ Ψ.source,
      ContDiffAt ℝ ∞ (fun z => A (Shell.poleCoord σ (Ψ z)) + shift) x := fun x hx =>
    ((A.contDiff.contDiffAt).comp x
      ((Shell.contDiffAt_poleCoord (hin x hx).2).comp x (hΨ x hx))).add contDiffAt_const
  let c : SubdomainChart 3 carrier :=
    { toFlat := e
      contMDiffOn := contMDiffOn_iff_contDiffOn.2 fun x hx => (hG x (hes ▸ hx)).contDiffWithinAt
      contMDiffOn_symm := contMDiffOn_iff_contDiffOn.2 fun y hy => by
        obtain ⟨-, hy1, hy2⟩ := hy
        exact (((hΨ' _ hy2).comp y ((Shell.contDiffAt_poleCoordInv σ hy1).comp y
          (A.symm.contDiff.contDiffAt.comp y (contDiffAt_id.add contDiffAt_const))))
            ).contDiffWithinAt
      mem_iff := fun x hx => by
        have hx' : x ∈ Ψ.source := hes ▸ hx
        refine iff_of_true (hin x hx').1.le ?_
        rw [hev]
        exact (hshift _ (Shell.poleCoord_mem hσ (hin x hx').2)).le }
  let E : OpenPartialHomeomorph HoledShell (EuclideanHalfSpace 3) := c.chart p
  have hE : ∀ r : HoledShell, r.val ∈ e.source →
      (E r).1 = A (Shell.poleCoord σ (Ψ r.val)) + shift :=
    fun r hr => c.chart_apply p hr
  refine ⟨?_, E, IsManifold.subset_maximalAtlas ⟨c, p, rfl⟩,
    (hes.symm ▸ hp : p.val ∈ e.source), fun q hq => ?_⟩
  · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint p).2
      fun h => (hin _ hp).1.ne' ((isBoundaryPoint_iff p).1 h)
  have hqs : q.val ∈ Ψ.source := hes ▸ (hq : q.val ∈ e.source)
  rw [hE q hq, hE p (hes.symm ▸ hp)]
  have hloc : (fun r : HoledShell => (E r).1) =ᶠ[𝓝 q]
      (fun x => A (Shell.poleCoord σ (Ψ x)) + shift) ∘ val := by
    filter_upwards [continuous_val.continuousAt.eventually
      (e.open_source.mem_nhds (hq : q.val ∈ e.source))] with r hr
    exact hE r hr
  have hd : mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) (fun r : HoledShell => (E r).1) q =
      (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (fun x => A (Shell.poleCoord σ (Ψ x)) + shift) q.val).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) val q) :=
    hloc.mfderiv_eq.trans (mfderiv_comp q ((hG _ hqs).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_val q).mdifferentiableAt (by simp)))
  refine (congrArg (fun L : TangentSpace (𝓡∂ 3) q →L[ℝ] Space => L (field P q)) hd).trans ?_
  show mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (fun x => A (Shell.poleCoord σ (Ψ x)) + shift) q.val
    (mvfderiv (𝓡∂ 3) val q (field P q)) = _
  rw [mfderiv_eq_fderiv, mvfderiv_field]
  set v := spaceField P q.val
  have hc : HasDerivAt (fun t : ℝ => q.val + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q.val
  have hc' : HasDerivAt (fun t : ℝ => Ψ (q.val + t • v))
      (Shell.ambientField 0 0 (Ψ q.val)) 0 := by
    rw [← hfield _ hqs]
    exact ((hΨ _ hqs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc
      (by simp)
  have h1 := Shell.hasDerivAt_poleCoord (a := 0) (b := 0) hσ
    (c := fun t : ℝ => Ψ (q.val + t • v)) (t := 0) (by simpa using hc')
    (by simpa using (hin _ hqs).2)
  have h2 := (A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).add_const shift
  have h3 := (((hG _ hqs).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
    hc (by simp)
  refine (h3.unique h2).trans ?_
  simp only [zero_smul, add_zero]
  ext i
  have h := congrArg (fun w : Space => w i) (hA (Shell.poleCoord σ (Ψ q.val)))
  simp [hp0, Shell.poleCoord_polePoint hσ] at h ⊢
  exact h

/-- Coordinates near a pole of the middle sphere. -/
def outerChart (σ : ℝ) : OpenPartialHomeomorph Space Space :=
  OpenPartialHomeomorph.ofSet (poleSource σ)
    ((isOpen_lt Shell.contDiff_level.continuous.abs continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_norm)
        (continuous_const.mul (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous)))

theorem polePoint_mem_carrier {σ : ℝ} (hσ : σ ^ 2 = 1) : polePoint σ ∈ carrier := by
  refine mem_carrier_iff.2 ⟨Shell.polePoint_mem hσ, (margin_of_far fun h => ?_).le⟩
  have h2 : |coord (polePoint σ) 2| ≤ ‖coord (polePoint σ)‖ :=
    PiLp.norm_apply_le (coord (polePoint σ)) 2
  rw [show coord (polePoint σ) 2 = 10 * axial (polePoint σ) by simp [coord],
    Shell.axial_polePoint hσ, abs_mul, ← Real.sqrt_sq_eq_abs σ, hσ, Real.sqrt_one] at h2
  norm_num at h2
  linarith

/-- The pole `σ` of the middle sphere. -/
def outerPole (σ : ℝ) (hσ : σ ^ 2 = 1) : HoledShell :=
  mk (polePoint σ) (polePoint_mem_carrier hσ)

theorem outerChart_facts (P : Twists) {σ : ℝ} (hσ : σ ^ 2 = 1) {x : Space}
    (hx : x ∈ poleSource σ) : 0 < gauge x ∧ spaceField P x = Shell.ambientField 0 0 x := by
  have hz : 9 / 10 < |axial x| := by
    have h := Shell.lt_mul_axial hx
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  refine ⟨mul_pos (Shell.poleSource_subset_interior hx) (margin_of_far fun h => ?_), ?_⟩
  · have h2 : |coord x 2| ≤ ‖coord x‖ := PiLp.norm_apply_le (coord x) 2
    rw [show coord x 2 = 10 * axial x by simp [coord], abs_mul,
      abs_of_pos (show (0 : ℝ) < 10 by norm_num)] at h2
    linarith
  · rw [spaceField_of_axial P (by linarith), meridian, Shell.ambientField, levelSpeed,
      Shell.levelRate, twistTerm_eq_zero (Or.inr (by linarith)),
      Shell.twistRate_eq_zero (by linarith)]

theorem hasStandardZero_outerPole (P : Twists) {σ : ℝ} (hσ : σ ^ 2 = 1) (A : Space ≃L[ℝ] Space)
    (k : ℕ) (shift : Space) (hshift : ∀ y ∈ Shell.poleTarget, 0 < (A y + shift) 0)
    (hA : ∀ y : Space, A !₂[-σ * y 0, -σ * y 1, σ * y 2] =
      WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * A y i) :
    HasStandardZero (field P) (outerPole σ hσ) k := by
  have he : (outerChart σ : Space → Space) = id := rfl
  have he' : ((outerChart σ).symm : Space → Space) = id := rfl
  have hs : (outerChart σ).source = poleSource σ := rfl
  refine hasStandardZero_pole P hσ (outerChart σ) (fun x _ => by rw [he]; exact contDiffAt_id)
    (fun x _ => by rw [he']; exact contDiffAt_id)
    (fun x hx => ⟨(outerChart_facts P hσ (hs ▸ hx)).1, by rw [he]; exact hs ▸ hx⟩)
    (fun x hx => ?_) (outerPole σ hσ)
    (by rw [hs]; exact Shell.polePoint_mem_poleSource hσ) (by rw [he]; rfl) A k shift hshift hA
  rw [he, fderiv_id, (outerChart_facts P hσ (hs ▸ hx)).2]
  rfl

theorem single_mem_box {σ : ℝ} (hσ : σ ^ 2 = 1) : EuclideanSpace.single 2 σ ∈ box := by
  refine closedBall_subset_box (mem_closedBall_zero_iff.2 ?_)
  rw [PiLp.norm_single, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hσ, Real.sqrt_one]
  norm_num

theorem norm_single_sign {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ‖(EuclideanSpace.single 2 σ : Space)‖ = 1 := by
  rw [PiLp.norm_single, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hσ, Real.sqrt_one]

/-- The pole `σ` of the unit sphere about the centre of the chart. -/
def innerPole (σ : ℝ) (hσ : σ ^ 2 = 1) : HoledShell :=
  mk (point (EuclideanSpace.single 2 σ))
    (point_mem_carrier (single_mem_box hσ) (by rw [norm_single_sign hσ]; norm_num))

/-- Coordinates near a pole of the unit sphere about the centre. -/
def innerChart (σ : ℝ) : OpenPartialHomeomorph Space Space :=
  (chart.trans stretchHomeomorph).trans (outerChart σ)

theorem innerChart_source {σ : ℝ} {x : Space} (hx : x ∈ (innerChart σ).source) :
    x ∈ domain ∧ coord x ∈ collarBox ∧ logStretch (coord x) ∈ poleSource σ :=
  ⟨hx.1.1, hx.1.2, hx.2⟩

theorem innerChart_facts (P : Twists) {σ : ℝ} (hσ : σ ^ 2 = 1) {x : Space}
    (hx : x ∈ (innerChart σ).source) : 0 < gauge x ∧
      fderiv ℝ (innerChart σ) x (spaceField P x) =
        Shell.ambientField 0 0 (innerChart σ x) := by
  obtain ⟨hdom, hcol, hpole⟩ := innerChart_source hx
  set y := coord x
  have hy : y ∈ box := coord_mem hdom
  have hpy : point y = x := point_coord hdom
  have hnp : 0 < ‖y‖ := norm_pos_iff.2 hcol.1
  have hle : ‖y‖ < 5 / 2 := by
    have h := (Real.log_le_iff_le_exp hnp).1 (abs_lt.1 hcol.2).2.le
    have := Real.exp_one_lt_d9
    have := Real.exp_lt_exp.2 (show (1 / 4 : ℝ) < 1 by norm_num)
    norm_num at *
    nlinarith [Real.exp_bound' (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (n := 4)
      (by norm_num)]
  have hge : 1 / 2 < ‖y‖ := by
    have h := (Real.le_log_iff_exp_le hnp).1 (abs_lt.1 hcol.2).1.le
    have := Real.add_one_le_exp (-(1 / 4) : ℝ)
    linarith
  have h2 : |y 2| < 5 / 2 := (PiLp.norm_apply_le y 2).trans_lt hle
  have hpolar : 9 / 10 < |polar y| := by
    have h := Shell.lt_mul_axial hpole
    rw [show axial (logStretch y) = polar y from (logStretch_facts hcol).2.2 2] at h
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  refine ⟨mul_pos (shellGauge_pos_of_mem_domain hdom) (margin_of_far fun _ => hge), ?_⟩
  show fderiv ℝ (logStretch ∘ coord) x (spaceField P x) = Shell.ambientField 0 0 (logStretch y)
  rw [fderiv_comp x ((contDiffAt_logStretch hcol).differentiableAt (by simp))
      ((contDiffAt_coord hdom).differentiableAt (by simp))]
  show fderiv ℝ logStretch y (fderiv ℝ coord x (spaceField P x)) = _
  rw [← hpy, spaceField_central P hy hge.le h2, fderiv_coord_comp hy,
    fderiv_logStretch_centralField P hcol hpolar]

theorem hasStandardZero_innerPole (P : Twists) {σ : ℝ} (hσ : σ ^ 2 = 1) (A : Space ≃L[ℝ] Space)
    (k : ℕ) (shift : Space) (hshift : ∀ y ∈ Shell.poleTarget, 0 < (A y + shift) 0)
    (hA : ∀ y : Space, A !₂[-σ * y 0, -σ * y 1, σ * y 2] =
      WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * A y i) :
    HasStandardZero (field P) (innerPole σ hσ) k := by
  have hb := single_mem_box hσ
  have hco : coord (point (EuclideanSpace.single 2 σ)) = EuclideanSpace.single 2 σ :=
    coord_point hb
  have hst : logStretch (EuclideanSpace.single 2 σ) = polePoint σ := by
    rw [logStretch, norm_single_sign hσ, Real.log_one]
    ext i
    fin_cases i <;> simp [polePoint, mul_comm]
  have hmem : (EuclideanSpace.single 2 σ : Space) ∈ collarBox :=
    ⟨norm_pos_iff.1 (by rw [norm_single_sign hσ]; norm_num),
      by rw [norm_single_sign hσ, Real.log_one]; norm_num⟩
  refine hasStandardZero_pole P hσ (innerChart σ) (fun x hx => ?_) (fun z hz => ?_)
    (fun x hx => ⟨(innerChart_facts P hσ hx).1, (innerChart_source hx).2.2⟩)
    (fun x hx => (innerChart_facts P hσ hx).2) _ ?_ ?_ A k shift hshift hA
  · obtain ⟨hdom, hcol, -⟩ := innerChart_source hx
    exact (contDiffAt_logStretch hcol).comp x (contDiffAt_coord hdom)
  · obtain ⟨-, hz1, hz2⟩ := hz
    exact (contDiffAt_point hz2).comp z (contDiffAt_expShrink hz1)
  · refine ⟨⟨point_mem hb, ?_⟩, ?_⟩
    · show coord (point _) ∈ collarBox
      rw [hco]
      exact hmem
    · show logStretch (coord (point _)) ∈ poleSource σ
      rw [hco, hst]
      exact Shell.polePoint_mem_poleSource hσ
  · show logStretch (coord (point _)) = _
    rw [hco, hst]

/-! ### The four zeros -/

/-- The zeros of index one: the south poles. -/
def lowerPole : Fin 2 → HoledShell := ![outerPole (-1) (by norm_num), innerPole (-1) (by norm_num)]

/-- The zeros of index two: the north poles. -/
def upperPole : Fin 2 → HoledShell := ![outerPole 1 (by norm_num), innerPole 1 (by norm_num)]

theorem axial_innerPole {σ : ℝ} (hσ : σ ^ 2 = 1) : axial (innerPole σ hσ).val = σ / 10 := by
  rw [innerPole, val_mk, axial_point (single_mem_box hσ)]
  simp

/-- The south poles are zeros of index one at negative height. -/
theorem isLowerSaddle_lowerPole (P : Twists) (i : Fin 2) :
    IsLowerSaddle (field P) height (lowerPole i) := by
  let Q : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  have hs : ∀ y ∈ Shell.poleTarget, 0 <
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Q).toContinuousLinearEquiv y +
        !₂[2, 0, 0] : Space) 0 := fun y hy => by
    simp [Q, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    linarith [(abs_lt.1 hy.1).1]
  have hr : ∀ y : Space, (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Q).toContinuousLinearEquiv
      !₂[-(-1) * y 0, -(-1) * y 1, -1 * y 2] = WithLp.toLp 2 fun i : Fin 3 =>
        (if (i : ℕ) < 1 then -1 else 1) *
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Q).toContinuousLinearEquiv y i := fun y => by
    ext i
    fin_cases i <;>
      simp [Q, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]
  fin_cases i
  · refine ⟨hasStandardZero_outerPole P (by norm_num) _ 1 _ hs hr, height_neg ?_⟩
    simp [lowerPole, outerPole, Shell.axial_polePoint]
  · refine ⟨hasStandardZero_innerPole P (by norm_num) _ 1 _ hs hr, height_neg ?_⟩
    simp [lowerPole, axial_innerPole]
    norm_num

/-- The north poles are zeros of index two at positive height. -/
theorem isUpperSaddle_upperPole (P : Twists) (i : Fin 2) :
    IsUpperSaddle (field P) height (upperPole i) := by
  have hs : ∀ y ∈ Shell.poleTarget,
      0 < ((ContinuousLinearEquiv.refl ℝ Space) y + !₂[2, 0, 0] : Space) 0 := fun y hy => by
    simp
    nlinarith [hy.2, sq_nonneg (y 1)]
  have hr : ∀ y : Space, (ContinuousLinearEquiv.refl ℝ Space) !₂[-1 * y 0, -1 * y 1, 1 * y 2] =
      WithLp.toLp 2 fun i : Fin 3 =>
        (if (i : ℕ) < 2 then -1 else 1) * (ContinuousLinearEquiv.refl ℝ Space) y i := fun y => by
    ext i
    fin_cases i <;> simp
  fin_cases i
  · refine ⟨hasStandardZero_outerPole P (by norm_num) _ 2 _ hs hr, height_pos ?_⟩
    simp [upperPole, outerPole, Shell.axial_polePoint]
  · refine ⟨hasStandardZero_innerPole P (by norm_num) _ 2 _ hs hr, height_pos ?_⟩
    simp [upperPole, axial_innerPole]

end Sutured.HoledShell
