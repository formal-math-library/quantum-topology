import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Planar.Turning
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Scale
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Stages
import Canon.TangleGeneral.Generation.Proofs.BirthPath.Member

/-!
# Families of stages over turns with signs

Over turns with signs, a time of a birth and a straightening, the stages are planar curves in the
direction of the starts, turned over by the sign about a height which falls from two to zero with
the straightening.  In any intervals they form families of curves on all parameters, turned to
the vertical by the scales of the stages.

## Main definitions

* `TangleGeneral.DimensionOne.StageData`: turns with signs, a time and a straightening.
* `TangleGeneral.DimensionOne.StageData.curve`: the families of curves.

## Main results

* `TangleGeneral.DimensionOne.StageData.velocity_curve`: their velocities.
-/

open Real Set TangleGeneral.Generation HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ}

/-- Turns with signs, a time of a birth and a straightening. -/
structure StageData (k l : ℕ) extends BirthPath.Data k l where
  /-- The straightening. -/
  straight : (Fin (l + 1) → ℝ) → ℝ
  /-- The straightening is smooth. -/
  smooth_straight : ContDiff ℝ ∞ straight

namespace StageData

variable (D : StageData k l)

/-- The time and the straightening at a parameter. -/
def stagePoint (σ : Fin (l + 1) → ℝ) : ℝ × ℝ :=
  (D.time σ, D.straight σ)

/-- **The stage at a parameter.** -/
def stage (σ : Fin (l + 1) → ℝ) : ZigStage :=
  stageAt ⟨D.time σ, D.time_mem σ⟩ (D.straight σ)

/-- The height about which the stages are turned over. -/
def offset (σ : Fin (l + 1) → ℝ) : ℝ :=
  2 * (1 - smoothTransition (2 * D.straight σ - 1))

/-- The horizontal coordinate along the starts. -/
def acrossAt (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  (D.stage q.2).across q.1

/-- The height of the stages. -/
def heightAt (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  (D.stage q.2).height q.1

/-- The point of a stage. -/
def path (q : ℝ × (Fin (l + 1) → ℝ)) : Fin (k + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (D.acrossAt q • D.dir q.2) (D.sign * D.heightAt q + D.offset q.2)

/-- The stage point is smooth. -/
theorem contDiff_stagePoint : ContDiff ℝ ∞ D.stagePoint :=
  D.smooth_time.prodMk D.smooth_straight

/-- The two coordinates are smooth. -/
theorem contDiff_coords : ContDiff ℝ ∞ D.acrossAt ∧ ContDiff ℝ ∞ D.heightAt := by
  obtain ⟨hμ, hc, ha, hf, ht, hσ⟩ := contDiff_stage
  have hp : ContDiff ℝ ∞ fun q : ℝ × (Fin (l + 1) → ℝ) ↦ D.stagePoint q.2 :=
    D.contDiff_stagePoint.comp contDiff_snd
  exact ⟨(hσ.comp hp).mul
      (((contDiff_const.sub (hμ.comp hp)).mul (contDiff_zigAcross.comp contDiff_fst)).add
        ((hμ.comp hp).mul (((hf.comp hp).mul (contDiff_birthAcross.comp contDiff_fst)).add
          ((ht.comp hp).mul contDiff_fst)))),
    contDiff_zigMix.comp (((hμ.comp hp).prodMk ((hc.comp hp).prodMk (ha.comp hp))).prodMk
      contDiff_fst)⟩

/-- The points are smooth. -/
theorem contDiff_path : ContDiff ℝ ∞ D.path := contDiff_pi.2 fun i ↦ by
  cases i using Fin.lastCases with
  | cast i =>
    simp only [path, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    exact D.contDiff_coords.1.mul ((contDiff_apply ℝ ℝ i).comp (D.contDiff_dir.comp contDiff_snd))
  | last =>
    simp only [path, Fin.snoc_last]
    exact (contDiff_const.mul D.contDiff_coords.2).add
      ((contDiff_const.mul (contDiff_const.sub (smoothTransition.contDiff.comp
        ((contDiff_const.mul (D.smooth_straight.comp contDiff_snd)).sub contDiff_const)))))

/-- The vertical velocity. -/
def climb (q : ℝ × ExtSimplex l) : ℝ :=
  D.sign * zigSlope (D.stage q.2.1).mix (D.stage q.2.1).centre (D.stage q.2.1).factor q.1

/-- The absolute vertical velocity is that of the stage. -/
theorem abs_climb (q : ℝ × ExtSimplex l) : |D.climb q| =
    |zigSlope (D.stage q.2.1).mix (D.stage q.2.1).centre (D.stage q.2.1).factor q.1| := by
  rw [climb, abs_mul, D.abs_sign, one_mul]

/-- The velocities of the points along a member. -/
theorem hasDerivAt_path (τ : ℝ) (s : ExtSimplex l) :
    HasDerivAt (fun v ↦ D.path (v, s.1))
      (Fin.snoc (α := fun _ ↦ ℝ) (deriv (D.stage s.1).across τ • D.dir s.1) (D.climb (τ, s))) τ :=
  hasDerivAt_pi.2 fun i ↦ by
    cases i using Fin.lastCases with
    | cast i =>
      simp only [path, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      exact ((D.stage s.1).hasDerivAt_across τ).differentiableAt.hasDerivAt.mul_const _
    | last =>
      simp only [path, Fin.snoc_last]
      exact ((hasDerivAt_zigMix (D.stage s.1).mix (D.stage s.1).centre (D.stage s.1).factor
        τ).const_mul D.sign).add_const _

/-- The velocities of the points. -/
theorem fderiv_path (τ : ℝ) (s : ExtSimplex l) : fderiv ℝ D.path (τ, s.1) (1, 0) =
    Fin.snoc (α := fun _ ↦ ℝ) (deriv (D.stage s.1).across τ • D.dir s.1) (D.climb (τ, s)) :=
  ((D.contDiff_path.differentiable (by simp) (τ, s.1)).hasFDerivAt.comp_hasDerivAt τ
    (f := fun v : ℝ ↦ (v, s.1))
    ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ s.1))).unique (D.hasDerivAt_path τ s)

/-- The threshold at a parameter. -/
def thresholdAt (q : ℝ × ExtSimplex l) : ℝ :=
  (D.stage q.2.1).threshold

/-- The clock's argument. -/
def clockArg (q : ℝ × ExtSimplex l) : ℝ :=
  D.climb q / (8 * D.thresholdAt q)

/-- The stage at a point is continuous. -/
theorem continuous_stagePointAt : Continuous fun q : ℝ × ExtSimplex l ↦ D.stagePoint q.2.1 :=
  D.contDiff_stagePoint.continuous.comp (continuous_subtype_val.comp continuous_snd)

/-- The threshold is continuous. -/
theorem continuous_thresholdAt : Continuous D.thresholdAt := by
  have hμ := contDiff_stage.1.continuous.comp D.continuous_stagePointAt
  exact (((continuous_const.sub hμ).mul
    (contDiff_stage.2.2.2.2.2.continuous.comp D.continuous_stagePointAt)).div_const 2).add
      (hμ.div_const 128)

/-- The vertical velocity is continuous. -/
theorem continuous_climb : Continuous D.climb := by
  obtain ⟨hμ, hc, ha, -, -, -⟩ := contDiff_stage
  have hp := D.continuous_stagePointAt
  have hs := contDiff_zigStep.continuous.comp (continuous_fst : Continuous fun q :
    ℝ × ExtSimplex l ↦ q.1)
  have hd := (contDiff_zigStep.continuous_deriv (by simp)).comp (continuous_fst :
    Continuous fun q : ℝ × ExtSimplex l ↦ q.1)
  have h₀ : Continuous fun q : ℝ × ExtSimplex l ↦ zigHeightSlope q.1 :=
    (((continuous_const.sub hs).mul (continuous_const.mul
      (continuous_fst.add continuous_const))).add (hs.mul (continuous_const.mul
        (continuous_fst.sub continuous_const)))).add
      (hd.mul ((continuous_const.mul (continuous_fst.pow 2)).sub continuous_const))
  exact continuous_const.mul (((continuous_const.sub (hμ.continuous.comp hp)).mul h₀).add
    ((hμ.continuous.comp hp).mul ((continuous_const.mul (ha.continuous.comp hp)).mul
      ((continuous_fst.pow 2).sub (hc.continuous.comp hp)))))

/-- The clock's argument is continuous. -/
theorem continuous_clockArg : Continuous D.clockArg :=
  D.continuous_climb.div (continuous_const.mul D.continuous_thresholdAt) fun q ↦
    mul_ne_zero (by norm_num) (D.stage q.2.1).threshold_pos.ne'

/-- The scale is continuous. -/
theorem continuous_scaleAt :
    Continuous fun q : ℝ × ExtSimplex l ↦ (D.stage q.2.1).scale q.1 (D.climb q) := by
  obtain ⟨hμ, -, -, hf, ht, hσ⟩ := contDiff_stage
  have hp := D.continuous_stagePointAt
  have hb := D.continuous_climb.abs
  have hn : Continuous fun q : ℝ × ExtSimplex l ↦
      max 0 (min 1 (2 - |D.climb q| / D.thresholdAt q)) :=
    continuous_const.max (continuous_const.min (continuous_const.sub
      (hb.div D.continuous_thresholdAt fun q ↦ (D.stage q.2.1).threshold_pos.ne')))
  exact ((continuous_const.sub (hμ.continuous.comp hp)).mul
    (((hσ.continuous.comp hp).div_const 2).max hb)).add
    ((hμ.continuous.comp hp).mul ((hn.mul ((hσ.continuous.comp hp).mul
      (((hf.continuous.comp hp).mul
        ((contDiff_birthAcross.continuous_deriv (by simp)).comp continuous_fst)).add
          (ht.continuous.comp hp)))).add ((continuous_const.sub hn).mul hb)))

/-- **The turning data of the stages.** -/
def turning : PlanarTurning l where
  across q := deriv (D.stage q.2.1).across q.1
  climb := D.climb
  scale q := (D.stage q.2.1).scale q.1 (D.climb q)
  clock q := middlePart (D.clockArg q)
  weight q := 8 * D.thresholdAt q * max 1 (2 * |D.clockArg q|) /
    (D.stage q.2.1).scale q.1 (D.climb q)
  continuous_across := by
    have hc : Continuous fun q : ℝ × (Fin (l + 1) → ℝ) ↦ fderiv ℝ D.acrossAt q (1, 0) :=
      (D.contDiff_coords.1.continuous_fderiv (by simp)).clm_apply continuous_const
    refine (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).congr
      fun q ↦ ?_
    exact ((D.contDiff_coords.1.differentiable (by simp) (q.1, q.2.1)).hasFDerivAt.comp_hasDerivAt
      q.1 (f := fun v : ℝ ↦ (v, q.2.1))
      ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2.1))).deriv.symm
  continuous_scale := D.continuous_scaleAt
  continuous_clock :=
    (continuous_const.max (continuous_const.min continuous_id)).comp D.continuous_clockArg
  continuous_weight := ((continuous_const.mul D.continuous_thresholdAt).mul
    (continuous_const.max (continuous_const.mul D.continuous_clockArg.abs))).div
      D.continuous_scaleAt fun q ↦ ((D.stage q.2.1).scale_pos (D.abs_climb q)).ne'
  scale_pos q := (D.stage q.2.1).scale_pos (D.abs_climb q)
  clock_mem q := (abs_middlePart _).trans_le (reach_le _)
  weight_ne_zero q _ := (div_pos (mul_pos (mul_pos (by norm_num) (D.stage q.2.1).threshold_pos)
    (lt_max_of_lt_left one_pos)) ((D.stage q.2.1).scale_pos (D.abs_climb q))).ne'
  climb_eq q := by
    have hN := ((D.stage q.2.1).scale_pos (τ := q.1) (D.abs_climb q)).ne'
    have hν : D.thresholdAt q ≠ 0 := (D.stage q.2.1).threshold_pos.ne'
    have e := max_mul_middlePart (D.clockArg q)
    have e' : D.climb q = 8 * D.thresholdAt q * D.clockArg q := by
      rw [clockArg]; field_simp
    calc D.climb q = 8 * D.thresholdAt q * D.clockArg q := e'
      _ = 8 * D.thresholdAt q * (max 1 (2 * |D.clockArg q|) * middlePart (D.clockArg q)) := by
        rw [e]
      _ = _ := by field_simp
  across_eq q hq := by
    rw [abs_middlePart, reach] at hq
    have hz : |D.clockArg q| < 1 / 8 := (min_lt_iff.1 hq).resolve_right (by norm_num)
    refine ((D.stage q.2.1).scale_eq_deriv (D.abs_climb q) ?_).symm
    have hν : 0 < 8 * D.thresholdAt q := mul_pos (by norm_num) (D.stage q.2.1).threshold_pos
    rw [clockArg, abs_div, abs_of_pos hν, div_lt_iff₀ hν] at hz
    show |D.climb q| ≤ D.thresholdAt q
    linarith

variable {kk : Fin (k + 1) → ℕ} (I : ∀ i, IntSimplex (kk i) l)

/-- **The families of stages**, on all parameters. -/
def curve : OpenCurve I where
  dom := univ
  isOpen_dom := isOpen_univ
  path := D.path
  smooth_path := D.contDiff_path.contDiffOn
  injective s v w _ _ e := by
    have hd := D.member.dotProduct_dir_ne_zero s
    refine (D.stage s.1).injective ?_ ?_
    · by_contra hne
      refine hd (dotProduct_self_eq_zero.2 (funext fun i ↦ ?_))
      have := congrFun e i.castSucc
      simp only [path, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_mul_right_iff.1 this).resolve_left hne
    · have := congrFun e (Fin.last k)
      simp only [path, Fin.snoc_last, add_left_inj] at this
      exact mul_left_cancel₀ D.sign_ne_zero this
  proper Q _ hQ := by
    have hcont : Continuous fun p : ℝ × ExtSimplex l ↦
        ((D.path (p.1, p.2.1), p.2) : (Fin (k + 1) → ℝ) × ExtSimplex l) :=
      (D.contDiff_path.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).prodMk continuous_snd
    obtain ⟨R, hR⟩ := hQ.exists_bound_of_continuousOn
      (f := fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦ q.1 (Fin.last k) - D.offset q.2.1)
      (((continuous_apply _).comp continuous_fst).sub (continuous_const.mul
        (continuous_const.sub (smoothTransition.continuous.comp ((continuous_const.mul
          (D.smooth_straight.continuous.comp (continuous_subtype_val.comp continuous_snd))).sub
            continuous_const))))).continuousOn
    refine (IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := -max 4 R) (b := max 4 R)).prod (hQ.image continuous_snd))
      ((isClosed_univ.prod isClosed_univ).inter (hQ.isClosed.preimage hcont))
      fun p hp ↦ ⟨abs_le.1 ?_, ⟨_, hp.2, rfl⟩⟩).of_isClosed_subset
        (by
          show IsClosed {p : ℝ × ExtSimplex l | (p.1, p.2.1) ∈ univ ∧ _}
          simp only [mem_univ, true_and]
          exact hQ.isClosed.preimage hcont)
        fun p hp ↦ ⟨⟨trivial, trivial⟩, hp.2⟩
    by_contra hlt
    have h4 : 4 ≤ |p.1| := (le_max_left _ _).trans (not_le.1 hlt).le
    have := (D.stage p.2.1).abs_le_abs_height h4
    have hb : |(D.path (p.1, p.2.1)) (Fin.last k) - D.offset p.2.1| ≤ R := hR _ hp.2
    rw [path, Fin.snoc_last, add_sub_cancel_right, abs_mul, D.abs_sign, one_mul] at hb
    exact hlt ((this.trans hb).trans (le_max_right _ _))
  line q := D.turning.line D.member q
  continuousOn_line := (D.turning.continuous_line D.member).continuousOn
  line_ne_zero q _ := D.turning.line_ne_zero D.member q
  line_zero v s _ := by
    rw [D.turning.line_zero, D.fderiv_path]
    rfl
  line_one v s _ := D.turning.line_one D.member v s

/-- **The velocities of the families.** -/
theorem velocity_curve (τ : ℝ) (s : ExtSimplex l) : (D.curve I).velocity (τ, s.1) =
    Fin.snoc (α := fun _ ↦ ℝ) (deriv (D.stage s.1).across τ • D.dir s.1) (D.climb (τ, s)) :=
  D.fderiv_path τ s

end StageData

end TangleGeneral.DimensionOne
