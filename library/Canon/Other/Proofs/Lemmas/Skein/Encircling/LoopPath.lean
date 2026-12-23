import Canon.Other.Proofs.Lemmas.Skein.Encircling.Turn
import Canon.Other.Proofs.Lemmas.Skein.Layers.SmoothingGraph
import Canon.Other.Proofs.Lemmas.Skein.Spin.CornerParameter

/-!
# The strand that runs once along a round loop

When the crossing of a round loop with a strand that has been lifted to it is smoothed, the strand
runs up, once along the loop and on. The smoothed strand is given by one formula, with height a
non-decreasing function of the parameter, so it moves by isotopy to a graph over the height.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space IsLocalFamily)

/-- The first arc of a smoothing, in the coordinate along it. -/
def upperArc (u : ℝ) : ℝ := (u + smoothingWidth u) / 2

/-- The second arc of a smoothing, in the coordinate along it. -/
def lowerArc (u : ℝ) : ℝ := (u - smoothingWidth u) / 2

lemma upperArc_add_lowerArc (u : ℝ) : upperArc u + lowerArc u = u := by
  rw [upperArc, lowerArc]; ring

lemma upperArc_nonneg (u : ℝ) : 0 ≤ upperArc u := by
  have := abs_le.1 (abs_le_smoothingWidth u)
  rw [upperArc]; linarith

lemma lowerArc_nonpos (u : ℝ) : lowerArc u ≤ 0 := by
  have := abs_le.1 (abs_le_smoothingWidth u)
  rw [lowerArc]; linarith

lemma arcs_of_le_neg_half {u : ℝ} (h : u ≤ -(1 / 2)) : upperArc u = 0 ∧ lowerArc u = u := by
  have e : smoothingWidth u = -u := by
    rw [smoothingWidth_of_half_le_abs (by rw [abs_of_nonpos] <;> linarith),
      abs_of_nonpos (by linarith)]
  rw [upperArc, lowerArc, e]
  constructor <;> ring

lemma arcs_of_half_le {u : ℝ} (h : 1 / 2 ≤ u) : upperArc u = u ∧ lowerArc u = 0 := by
  have e : smoothingWidth u = u := by
    rw [smoothingWidth_of_half_le_abs (h.trans (le_abs_self _)), abs_of_nonneg (by linarith)]
  rw [upperArc, lowerArc, e]
  constructor <;> ring

lemma abs_arcs_lt_one {u : ℝ} (h : |u| < 1 / 2) : |upperArc u| < 1 ∧ |lowerArc u| < 1 := by
  have := smoothingWidth_le_abs_add u
  have := upperArc_nonneg u
  have := lowerArc_nonpos u
  rw [upperArc, lowerArc] at *
  rw [abs_of_nonneg ‹_›, abs_of_nonpos ‹_›]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  constructor <;> linarith

lemma contDiff_upperArc : ContDiff ℝ ∞ upperArc :=
  (contDiff_id.add contDiff_smoothingWidth).div_const _

lemma contDiff_lowerArc : ContDiff ℝ ∞ lowerArc :=
  (contDiff_id.sub contDiff_smoothingWidth).div_const _

lemma deriv_arcs (u : ℝ) :
    deriv upperArc u = (1 + deriv smoothingWidth u) / 2 ∧
      deriv lowerArc u = (1 - deriv smoothingWidth u) / 2 := by
  have h := (contDiff_smoothingWidth.differentiable (by simp) u).hasDerivAt
  exact ⟨(((hasDerivAt_id' u).add h).div_const 2).deriv,
    (((hasDerivAt_id' u).sub h).div_const 2).deriv⟩

lemma deriv_arcs_nonneg (u : ℝ) : 0 ≤ deriv upperArc u ∧ 0 ≤ deriv lowerArc u := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_deriv_smoothingWidth_le u)
  obtain ⟨e1, e2⟩ := deriv_arcs u
  constructor <;> linarith

lemma monotone_upperArc : Monotone upperArc :=
  monotone_of_deriv_nonneg (contDiff_upperArc.differentiable (by simp)) fun u =>
    (deriv_arcs_nonneg u).1

lemma monotone_lowerArc : Monotone lowerArc :=
  monotone_of_deriv_nonneg (contDiff_lowerArc.differentiable (by simp)) fun u =>
    (deriv_arcs_nonneg u).2

/-- The half width in the height of the box where the loop is smoothed. -/
def loopWidth : ℝ := 1 / 256

lemma loopWidth_pos : 0 < loopWidth := by norm_num [loopWidth]

/-- The parameter of the run along the loop at its start. -/
def startPos (σ : ℝ) : ℝ := (σ + 1 / 4) / loopWidth

/-- The parameter of the run along the loop at its end. -/
def finishPos (σ : ℝ) : ℝ := (σ - 1 / 4) / loopWidth

lemma startPos_sub_finishPos (σ : ℝ) : startPos σ - finishPos σ = 128 := by
  norm_num [startPos, finishPos, loopWidth]
  ring

/-- The angle run along the loop. -/
def runAngle (σ : ℝ) : ℝ :=
  4 * π * loopWidth * (upperArc (startPos σ) - upperArc (finishPos σ))

/-- The height before the two ends are brought to the faces. -/
def runHeight (σ : ℝ) : ℝ := loopWidth * (lowerArc (startPos σ) + upperArc (finishPos σ))

/-- The stretching of heights that leaves the middle fixed and moves both ends out. -/
def spreadHeight (v : ℝ) : ℝ :=
  v + 1 / 4 * (smoothTransition ((v - 1 / 32) * 16) - smoothTransition ((-v - 1 / 32) * 16))

/-- The height of the smoothed strand. -/
def loopHeight (σ : ℝ) : ℝ := spreadHeight (runHeight σ)

/-- How far the strand is lifted towards the loop. -/
def liftBump (y : ℝ) : ℝ := smoothTransition ((1 / 16 - y ^ 2) * (64 / 3))

/-- The distance from the axis of the loop. -/
def loopRadius (σ : ℝ) : ℝ :=
  3 / 4 - bend (upperArc (startPos σ) ^ 2) - bend (lowerArc (finishPos σ) ^ 2)

lemma spreadHeight_of_abs_le {v : ℝ} (h : |v| ≤ 1 / 32) : spreadHeight v = v := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [spreadHeight, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma spreadHeight_of_ge {v : ℝ} (h : 3 / 32 ≤ v) : spreadHeight v = v + 1 / 4 := by
  rw [spreadHeight, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma spreadHeight_of_le {v : ℝ} (h : v ≤ -(3 / 32)) : spreadHeight v = v - 1 / 4 := by
  rw [spreadHeight, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

lemma contDiff_spreadHeight : ContDiff ℝ ∞ spreadHeight :=
  contDiff_id.add (contDiff_const.mul
    ((smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).sub
      (smoothTransition.contDiff.comp ((contDiff_id.neg.sub contDiff_const).mul contDiff_const))))

lemma deriv_spreadHeight_pos (v : ℝ) : 1 ≤ deriv spreadHeight v := by
  have hs := fun x => (smoothTransition.contDiff (n := 1)).differentiable (by simp) x
  have h1 := (hs ((v - 1 / 32) * 16)).hasDerivAt.comp v
    (((hasDerivAt_id' v).sub_const (1 / 32)).mul_const 16)
  have h2 := (hs ((-v - 1 / 32) * 16)).hasDerivAt.comp v
    (((hasDerivAt_neg' v).sub_const (1 / 32)).mul_const 16)
  rw [show deriv spreadHeight v = _ from
    ((hasDerivAt_id' v).add ((h1.sub h2).const_mul (1 / 4))).deriv]
  have p1 := smoothTransition.monotone.deriv_nonneg (x := (v - 1 / 32) * 16)
  have p2 := smoothTransition.monotone.deriv_nonneg (x := (-v - 1 / 32) * 16)
  linarith

lemma strictMono_spreadHeight : StrictMono spreadHeight :=
  strictMono_of_deriv_pos fun v => one_pos.trans_le (deriv_spreadHeight_pos v)

lemma surjective_spreadHeight : Surjective spreadHeight := by
  refine contDiff_spreadHeight.continuous.surjective ?_ ?_
  · exact (Filter.tendsto_atTop_add_const_right _ (1 / 4) Filter.tendsto_id).congr'
      (Filter.eventually_atTop.2 ⟨3 / 32, fun v hv => (spreadHeight_of_ge hv).symm⟩)
  · exact (Filter.tendsto_atBot_add_const_right _ (-(1 / 4)) Filter.tendsto_id).congr'
      (Filter.eventually_atBot.2 ⟨-(3 / 32), fun v hv => by
        rw [spreadHeight_of_le hv]; simp [sub_eq_add_neg]⟩)

lemma liftBump_mem (y : ℝ) : liftBump y ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma liftBump_eq_one {y : ℝ} (h : |y| ≤ 1 / 8) : liftBump y = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs y, abs_nonneg y])

lemma liftBump_eq_zero {y : ℝ} (h : 1 / 4 ≤ |y|) : liftBump y = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs y, abs_nonneg y])

lemma contDiff_liftBump : ContDiff ℝ ∞ liftBump :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)

lemma contDiff_startPos : ContDiff ℝ ∞ startPos :=
  (contDiff_id.add contDiff_const).div_const _

lemma contDiff_finishPos : ContDiff ℝ ∞ finishPos :=
  (contDiff_id.sub contDiff_const).div_const _

lemma contDiff_runAngle : ContDiff ℝ ∞ runAngle :=
  contDiff_const.mul ((contDiff_upperArc.comp contDiff_startPos).sub
    (contDiff_upperArc.comp contDiff_finishPos))

lemma contDiff_runHeight : ContDiff ℝ ∞ runHeight :=
  contDiff_const.mul ((contDiff_lowerArc.comp contDiff_startPos).add
    (contDiff_upperArc.comp contDiff_finishPos))

lemma contDiff_loopHeight : ContDiff ℝ ∞ loopHeight := contDiff_spreadHeight.comp contDiff_runHeight

lemma contDiff_loopRadius : ContDiff ℝ ∞ loopRadius :=
  (contDiff_const.sub (contDiff_bend.comp ((contDiff_upperArc.comp contDiff_startPos).pow 2))).sub
    (contDiff_bend.comp ((contDiff_lowerArc.comp contDiff_finishPos).pow 2))

lemma loopRadius_mem (σ : ℝ) : loopRadius σ ∈ Icc (5 / 8 : ℝ) (3 / 4) := by
  have := bend_nonneg (upperArc (startPos σ) ^ 2)
  have := bend_nonneg (lowerArc (finishPos σ) ^ 2)
  have := bend_le (upperArc (startPos σ) ^ 2)
  have := bend_le (lowerArc (finishPos σ) ^ 2)
  rw [loopRadius]
  constructor <;> linarith

/-- The height and the angle together recover the parameter. -/
lemma runHeight_add_runAngle (σ : ℝ) : runHeight σ + runAngle σ / (4 * π) = σ + 1 / 4 := by
  have h : runAngle σ / (4 * π) =
      loopWidth * (upperArc (startPos σ) - upperArc (finishPos σ)) := by
    rw [runAngle, mul_assoc]
    exact mul_div_cancel_left₀ _ (by positivity)
  have h' := upperArc_add_lowerArc (startPos σ)
  have hs : loopWidth * startPos σ = σ + 1 / 4 := mul_div_cancel₀ _ loopWidth_pos.ne'
  rw [runHeight, h, ← hs]
  linear_combination loopWidth * h'

lemma monotone_runHeight : Monotone runHeight := fun a b h => by
  refine mul_le_mul_of_nonneg_left (add_le_add (monotone_lowerArc ?_) (monotone_upperArc ?_))
    loopWidth_pos.le <;>
  · simp only [startPos, finishPos]
    exact div_le_div_of_nonneg_right (by linarith) loopWidth_pos.le

lemma monotone_runAngle : Monotone runAngle := fun a b h => by
  have h1 : ∀ σ, upperArc (startPos σ) - upperArc (finishPos σ) =
      128 - (lowerArc (startPos σ) - lowerArc (finishPos σ)) := fun σ => by
    linarith [upperArc_add_lowerArc (startPos σ), upperArc_add_lowerArc (finishPos σ),
      startPos_sub_finishPos σ]
  rcases le_or_gt (finishPos b) (-(1 / 2)) with hb | hb
  · have ha : finishPos a ≤ -(1 / 2) := le_trans (by
      simp only [finishPos]; exact div_le_div_of_nonneg_right (by linarith) loopWidth_pos.le) hb
    simp only [runAngle, (arcs_of_le_neg_half hb).1, (arcs_of_le_neg_half ha).1]
    have hm := monotone_upperArc (show startPos a ≤ startPos b by
      simp only [startPos]; exact div_le_div_of_nonneg_right (by linarith) loopWidth_pos.le)
    exact mul_le_mul_of_nonneg_left (by linarith) (by have := loopWidth_pos; positivity)
  · refine mul_le_mul_of_nonneg_left ?_ (by have := loopWidth_pos; positivity)
    have hb1 : 1 / 2 ≤ startPos b := by linarith [startPos_sub_finishPos b]
    rcases le_or_gt (1 / 2) (startPos a) with ha | ha
    · rw [h1, h1, (arcs_of_half_le ha).2, (arcs_of_half_le hb1).2]
      have hm := monotone_lowerArc (show finishPos a ≤ finishPos b by
        simp only [finishPos]; exact div_le_div_of_nonneg_right (by linarith) loopWidth_pos.le)
      linarith
    · have hfa : finishPos a ≤ -(1 / 2) := by linarith [startPos_sub_finishPos a]
      rw [h1 b, (arcs_of_half_le hb1).2, (arcs_of_le_neg_half hfa).1]
      have hu : upperArc (startPos a) ≤ 1 / 2 :=
        (monotone_upperArc ha.le).trans (arcs_of_half_le le_rfl).1.le
      have hl : -(1 / 2) ≤ lowerArc (finishPos b) := by
        rw [← (arcs_of_le_neg_half (le_refl (-(1 / 2) : ℝ))).2]
        exact monotone_lowerArc hb.le
      linarith

/-- Before the loop the strand is the lifted straight one. -/
lemma running_of_le {σ : ℝ} (h : startPos σ ≤ -(1 / 2)) :
    runAngle σ = 0 ∧ runHeight σ = σ + 1 / 4 ∧ loopRadius σ = 11 / 16 := by
  have hf : finishPos σ ≤ -(1 / 2) := by linarith [startPos_sub_finishPos σ]
  obtain ⟨e1, -⟩ := arcs_of_le_neg_half h
  obtain ⟨e2, e2'⟩ := arcs_of_le_neg_half hf
  have ha : runAngle σ = 0 := by rw [runAngle, e1, e2]; ring
  refine ⟨ha, ?_, ?_⟩
  · have := runHeight_add_runAngle σ
    rw [ha, zero_div] at this
    linarith
  · rw [loopRadius, e1, e2', bend_eq_zero (s := finishPos σ ^ 2) (by nlinarith)]
    norm_num [bend, smoothTransition.one_of_one_le]

/-- After the loop the strand is again the lifted straight one. -/
lemma running_of_ge {σ : ℝ} (h : 1 / 2 ≤ finishPos σ) :
    runAngle σ = 2 * π ∧ runHeight σ = σ - 1 / 4 ∧ loopRadius σ = 11 / 16 := by
  have hs : 1 / 2 ≤ startPos σ := by linarith [startPos_sub_finishPos σ]
  obtain ⟨e1, e1'⟩ := arcs_of_half_le hs
  obtain ⟨e2, e2'⟩ := arcs_of_half_le h
  have ha : runAngle σ = 2 * π := by
    rw [runAngle, e1, e2, startPos_sub_finishPos, loopWidth]; ring
  refine ⟨ha, ?_, ?_⟩
  · have := runHeight_add_runAngle σ
    rw [ha, show 2 * π / (4 * π) = 1 / 2 by
      rw [div_eq_iff (by positivity : (4 * π) ≠ 0)]; ring] at this
    linarith
  · rw [loopRadius, e2', e1, bend_eq_zero (s := startPos σ ^ 2) (by nlinarith)]
    norm_num [bend, smoothTransition.one_of_one_le]

/-- In the middle the strand runs along the loop. -/
lemma running_of_mid {σ : ℝ} (h1 : 1 / 2 ≤ startPos σ) (h2 : finishPos σ ≤ -(1 / 2)) :
    runAngle σ = 4 * π * (σ + 1 / 4) ∧ runHeight σ = 0 ∧ loopRadius σ = 3 / 4 := by
  obtain ⟨e1, e1'⟩ := arcs_of_half_le h1
  obtain ⟨e2, e2'⟩ := arcs_of_le_neg_half h2
  have hh : runHeight σ = 0 := by rw [runHeight, e1', e2]; ring
  refine ⟨?_, hh, ?_⟩
  · have := runHeight_add_runAngle σ
    rw [hh, zero_add, div_eq_iff (by positivity : (4 * π) ≠ 0)] at this
    linarith
  · rw [loopRadius, e1, e2', bend_eq_zero (s := startPos σ ^ 2) (by nlinarith),
      bend_eq_zero (s := finishPos σ ^ 2) (by nlinarith)]
    ring

lemma runAngle_mem (σ : ℝ) : runAngle σ ∈ Icc (0 : ℝ) (2 * π) := by
  constructor
  · rw [← (running_of_le (σ := min σ (-1)) (by
      rw [startPos, div_le_iff₀ loopWidth_pos]
      norm_num [loopWidth]
      linarith [min_le_right σ (-1)])).1]
    exact monotone_runAngle (min_le_left _ _)
  · rw [← (running_of_ge (σ := max σ 1) (by
      rw [finishPos, le_div_iff₀ loopWidth_pos]
      norm_num [loopWidth]
      linarith [le_max_right σ 1])).1]
    exact monotone_runAngle (le_max_left _ _)

lemma running_of_le_third {σ : ℝ} (h : σ ≤ -(1 / 3)) :
    runAngle σ = 0 ∧ runHeight σ = σ + 1 / 4 ∧ loopRadius σ = 11 / 16 :=
  running_of_le (by rw [startPos, div_le_iff₀ loopWidth_pos]; norm_num [loopWidth]; linarith)

lemma running_of_ge_third {σ : ℝ} (h : 1 / 3 ≤ σ) :
    runAngle σ = 2 * π ∧ runHeight σ = σ - 1 / 4 ∧ loopRadius σ = 11 / 16 :=
  running_of_ge (by rw [finishPos, le_div_iff₀ loopWidth_pos]; norm_num [loopWidth]; linarith)

lemma loopHeight_of_far {σ : ℝ} (h : 3 / 8 ≤ |σ|) : loopHeight σ = σ := by
  rcases le_abs.1 h with h | h
  · rw [loopHeight, (running_of_ge_third (by linarith)).2.1, spreadHeight_of_ge (by linarith)]; ring
  · rw [loopHeight, (running_of_le_third (by linarith)).2.1, spreadHeight_of_le (by linarith)]; ring

lemma monotone_loopHeight : Monotone loopHeight :=
  strictMono_spreadHeight.monotone.comp monotone_runHeight

lemma abs_loopHeight_le {σ : ℝ} (h : |σ| ≤ 1 / 2) : |loopHeight σ| ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e1 := loopHeight_of_far (σ := -(1 / 2)) (by norm_num)
  have e2 := loopHeight_of_far (σ := 1 / 2) (by norm_num)
  exact abs_le.2 ⟨e1 ▸ monotone_loopHeight h1, e2 ▸ monotone_loopHeight h2⟩

/-- The position in the plane of the first and third axes. -/
def loopPos (e σ : ℝ) : ℝ × ℝ :=
  (loopRadius σ * liftBump (loopHeight σ) * cos (runAngle σ),
    -(e * (loopRadius σ * liftBump (loopHeight σ) * sin (runAngle σ))))

/-- The angle of the framing, radial along the loop. -/
def loopAngle (e σ : ℝ) : ℝ := π / 2 * liftBump (loopHeight σ) + e * runAngle σ

variable {e : ℝ}

lemma contDiff_loopPos : ContDiff ℝ ∞ (loopPos e) := by
  have h1 := contDiff_loopRadius.mul (contDiff_liftBump.comp contDiff_loopHeight)
  exact (h1.mul contDiff_runAngle.cos).prodMk
    (contDiff_const.mul (h1.mul contDiff_runAngle.sin)).neg

lemma loopPos_of_far {σ : ℝ} (h : 1 / 2 ≤ |σ|) : loopPos e σ = 0 := by
  rw [loopPos, liftBump_eq_zero (by rw [loopHeight_of_far (by linarith)]; linarith)]
  simp

lemma isPath_loopPos (he : e = 1 ∨ e = -1) : IsPath (loopPos e) := by
  refine ⟨contDiff_loopPos, fun σ h => loopPos_of_far h, fun σ => ?_⟩
  obtain ⟨r1, r2⟩ := loopRadius_mem σ
  obtain ⟨b1, b2⟩ := liftBump_mem (loopHeight σ)
  have hrb : loopRadius σ * liftBump (loopHeight σ) ∈ Icc (0 : ℝ) (3 / 4) :=
    ⟨mul_nonneg (by linarith) b1, by nlinarith⟩
  have key : ∀ c : ℝ, |c| ≤ 1 → |loopRadius σ * liftBump (loopHeight σ) * c| < 1 := fun c hc => by
    rw [abs_mul, abs_of_nonneg hrb.1]
    nlinarith [hrb.2, abs_nonneg c]
  refine ⟨key _ (abs_cos_le_one _), ?_⟩
  show |-(e * _)| < 1
  rw [abs_neg, abs_mul, show |e| = 1 by rcases he with rfl | rfl <;> simp, one_mul]
  exact key _ (abs_sin_le_one _)

lemma isTurning_loopAngle {k : ℤ} : IsTurning (loopAngle (k : ℝ)) k where
  smooth := (contDiff_const.mul (contDiff_liftBump.comp contDiff_loopHeight)).add
    (contDiff_const.mul contDiff_runAngle)
  low y hy := by
    rw [loopAngle, loopHeight_of_far (le_abs.2 (.inr (by linarith))),
      liftBump_eq_zero (le_abs.2 (.inr (by linarith))), (running_of_le_third (by linarith)).1]
    ring
  high y hy := by
    rw [loopAngle, loopHeight_of_far (le_abs.2 (.inl (by linarith))),
      liftBump_eq_zero (le_abs.2 (.inl (by linarith))), (running_of_ge_third (by linarith)).1]
    ring

/-- The height of the strand while it moves to a graph over the height. -/
def loopBlend (p : ℝ × ℝ) : ℝ :=
  (1 - smoothTransition p.1) * loopHeight p.2 + smoothTransition p.1 * p.2

/-- The smoothed strand on its way to a graph over the height. -/
def loopFamily (e : ℝ) (p : ℝ × ℝ) : Space × Space :=
  (graphPt (loopPos e p.2) (loopBlend p), graphPt (angleFrame (loopAngle e) p.2) 0)

lemma loopBlend_eq_self {s σ : ℝ} (h : 1 / 2 ≤ |σ|) : loopBlend (s, σ) = σ := by
  rw [loopBlend, loopHeight_of_far (by linarith)]; ring

lemma abs_loopHeight_lt_eighth {σ : ℝ} (h1 : -(1 / 2) ≤ startPos σ) (h2 : finishPos σ ≤ 1 / 2) :
    loopHeight σ = runHeight σ ∧ liftBump (loopHeight σ) = 1 := by
  have hr : |runHeight σ| ≤ 1 / 256 := by
    have a1 := monotone_lowerArc h1
    rw [(arcs_of_le_neg_half le_rfl).2] at a1
    have a2 := monotone_upperArc h2
    rw [(arcs_of_half_le le_rfl).1] at a2
    have := lowerArc_nonpos (startPos σ)
    have := upperArc_nonneg (finishPos σ)
    rw [runHeight, loopWidth, abs_le]
    constructor <;> linarith
  have hy : loopHeight σ = runHeight σ := spreadHeight_of_abs_le (by linarith)
  exact ⟨hy, liftBump_eq_one (by rw [hy]; linarith)⟩

lemma runAngle_pos {a : ℝ} (h : -(1 / 2) < startPos a) : 0 < runAngle a := by
  refine mul_pos (by have := loopWidth_pos; positivity) (sub_pos.2 ?_)
  have hf := startPos_sub_finishPos a
  rcases le_or_gt (finishPos a) (-(1 / 2)) with h' | h'
  · rw [(arcs_of_le_neg_half h').1]
    rcases lt_or_ge (startPos a) (1 / 2) with h'' | h''
    · have := smoothingWidth_pos (startPos a)
      rcases le_or_gt 0 (startPos a) with h0 | h0
      · rw [upperArc]; linarith
      · have hsq := sq_smoothingWidth (startPos a)
        have hb := bend_pos (show startPos a ^ 2 < 1 / 4 by nlinarith)
        rw [upperArc]
        nlinarith
    · rw [(arcs_of_half_le h'').1]; linarith
  · rw [(arcs_of_half_le (u := startPos a) (by linarith)).1]
    have := smoothingWidth_le_abs_add (finishPos a)
    rw [upperArc]
    rcases abs_cases (finishPos a) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith

lemma runAngle_eq_of_pos_eq {σ τ : ℝ} (he : e = 1 ∨ e = -1)
    (hy : runHeight σ = runHeight τ) (hp : loopPos e σ = loopPos e τ) :
    runAngle σ = runAngle τ := by
  have key : ∀ a b : ℝ, startPos a ≤ -(1 / 2) → runHeight a = runHeight b →
      runAngle b = runAngle a ∨ runAngle b ≠ 2 * π := fun a b ha hab => by
    obtain ⟨e1, e2, -⟩ := running_of_le ha
    refine .inr fun hb => ?_
    have := runHeight_add_runAngle b
    rw [hb, ← hab, e2, show 2 * π / (4 * π) = 1 / 2 by
      rw [div_eq_iff (by positivity : (4 * π) ≠ 0)]; ring] at this
    have hs : a + 1 / 4 ≤ -(1 / 512) := by
      rw [startPos, div_le_iff₀ loopWidth_pos] at ha; norm_num [loopWidth] at ha; linarith
    have hba : b = a + 1 / 2 := by linarith
    have hfb : finishPos b ≤ -(1 / 2) := by
      rw [finishPos, div_le_iff₀ loopWidth_pos]; norm_num [loopWidth]; linarith
    have hu := monotone_upperArc (show startPos b ≤ 255 / 2 by
      linarith [startPos_sub_finishPos b])
    rw [(arcs_of_half_le (u := 255 / 2) (by norm_num)).1] at hu
    rw [runAngle, (arcs_of_le_neg_half hfb).1, loopWidth] at hb
    nlinarith [pi_pos]
  by_cases hb : liftBump (loopHeight σ) = 0
  · -- on the straight ends the height decides
    have hend : ∀ a, liftBump (loopHeight a) = 0 →
        startPos a ≤ -(1 / 2) ∨ 1 / 2 ≤ finishPos a := fun a ha => by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      simp [(abs_loopHeight_lt_eighth hcon.1.le hcon.2.le).2] at ha
    have hb' : liftBump (loopHeight τ) = 0 := by rw [loopHeight, ← hy]; exact hb
    rcases hend σ hb with h1 | h1 <;> rcases hend τ hb' with h2 | h2
    · rw [(running_of_le h1).1, (running_of_le h2).1]
    · exact ((key σ τ h1 hy).resolve_right (not_not.2 (running_of_ge h2).1)).symm
    · exact (key τ σ h2 hy.symm).resolve_right (not_not.2 (running_of_ge h1).1)
    · rw [(running_of_ge h1).1, (running_of_ge h2).1]
  have hb2 : liftBump (loopHeight τ) = liftBump (loopHeight σ) := by rw [loopHeight, loopHeight, hy]
  obtain ⟨p1, p2⟩ := Prod.ext_iff.1 hp
  simp only [loopPos, hb2] at p1 p2
  have he' : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have p2' : loopRadius σ * liftBump (loopHeight σ) * sin (runAngle σ) =
      loopRadius τ * liftBump (loopHeight σ) * sin (runAngle τ) :=
    mul_left_cancel₀ he' (neg_inj.1 p2)
  have hr : loopRadius σ = loopRadius τ := by
    have : loopRadius σ ^ 2 = loopRadius τ ^ 2 := by
      refine mul_right_cancel₀ (pow_ne_zero 2 hb) ?_
      linear_combination (loopRadius σ * liftBump (loopHeight σ) * cos (runAngle σ) +
          loopRadius τ * liftBump (loopHeight σ) * cos (runAngle τ)) * p1 +
        (loopRadius σ * liftBump (loopHeight σ) * sin (runAngle σ) +
          loopRadius τ * liftBump (loopHeight σ) * sin (runAngle τ)) * p2' -
        (loopRadius σ * liftBump (loopHeight σ)) ^ 2 * sin_sq_add_cos_sq (runAngle σ) +
        (loopRadius τ * liftBump (loopHeight σ)) ^ 2 * sin_sq_add_cos_sq (runAngle τ)
    exact (pow_left_inj₀ (by linarith [(loopRadius_mem σ).1]) (by linarith [(loopRadius_mem τ).1])
      two_ne_zero).1 this
  have hne : loopRadius σ * liftBump (loopHeight σ) ≠ 0 :=
    mul_ne_zero (by linarith [(loopRadius_mem σ).1]) hb
  rw [← hr] at p1 p2'
  have hcs : cos (runAngle σ - runAngle τ) = 1 := by
    rw [cos_sub, mul_left_cancel₀ hne p1, mul_left_cancel₀ hne p2']
    linarith [sin_sq_add_cos_sq (runAngle τ)]
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 hcs
  obtain ⟨a1, a2⟩ := runAngle_mem σ
  obtain ⟨b1, b2⟩ := runAngle_mem τ
  have hk' : -1 ≤ k ∧ k ≤ 1 := by
    have := two_pi_pos
    constructor
    · exact_mod_cast (show (-1 : ℝ) ≤ k by nlinarith)
    · exact_mod_cast (show (k : ℝ) ≤ 1 by nlinarith)
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
  · -- the start and the end of the run have heights of opposite signs
    push_cast at hk
    have ht : runAngle τ = 2 * π := by linarith
    have hs0 : runAngle σ = 0 := by linarith
    rcases le_or_gt (startPos σ) (-(1 / 2)) with h | h
    · exact ((key σ τ h hy).resolve_right (not_not.2 ht)).symm
    · exact absurd hs0 (runAngle_pos h).ne'
  · push_cast at hk; linarith
  · push_cast at hk
    have ht : runAngle σ = 2 * π := by linarith
    have hs0 : runAngle τ = 0 := by linarith
    rcases le_or_gt (startPos τ) (-(1 / 2)) with h | h
    · exact (key τ σ h hy.symm).resolve_right (not_not.2 ht)
    · exact absurd hs0 (runAngle_pos h).ne'

lemma injective_loopFamily (he : e = 1 ∨ e = -1) (s a b : ℝ)
    (h : (loopFamily e (s, a)).1 = (loopFamily e (s, b)).1) : a = b := by
  have hy : loopBlend (s, a) = loopBlend (s, b) := congrArg (fun p : Space => p 1) h
  have hp : loopPos e a = loopPos e b := by
    have h0 := congrArg (fun p : Space => p 0) h
    have h2 := congrArg (fun p : Space => p 2) h
    exact Prod.ext h0 h2
  obtain ⟨t0, t1⟩ := LineKink.smoothTransition_mem s
  rcases t0.eq_or_lt with ht | ht
  · simp only [loopBlend, ← ht, sub_zero, one_mul, zero_mul, add_zero] at hy
    have hr := strictMono_spreadHeight.injective hy
    have ha := runHeight_add_runAngle a
    have hb := runHeight_add_runAngle b
    rw [hr, runAngle_eq_of_pos_eq he hr hp] at ha
    linarith
  · by_contra hne
    simp only [loopBlend] at hy
    rcases lt_or_gt_of_ne hne with hlt | hlt <;>
      nlinarith [monotone_loopHeight hlt.le, mul_lt_mul_of_pos_left hlt ht]

lemma independent_loopFamily (he : e = 1 ∨ e = -1) (s σ : ℝ) : LinearIndependent ℝ
    ![deriv (fun u => (loopFamily e (s, u)).1) σ, (loopFamily e (s, σ)).2] := by
  have hd := fun {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) => (hf.differentiable (by simp) σ).hasDerivAt
  have hdR := hd contDiff_loopRadius
  have hdB := hd (contDiff_liftBump.comp contDiff_loopHeight)
  have hdT := hd contDiff_runAngle
  have hx := (hdR.mul hdB).mul hdT.cos
  have hz := (((hdR.mul hdB).mul hdT.sin).const_mul e).neg
  have hy : HasDerivAt (fun u => loopBlend (s, u))
      ((1 - smoothTransition s) * deriv loopHeight σ + smoothTransition s * 1) σ :=
    ((hd contDiff_loopHeight).const_mul (1 - smoothTransition s)).fun_add
      ((hasDerivAt_id' σ).const_mul (smoothTransition s))
  have hder : HasDerivAt (fun u => (loopFamily e (s, u)).1)
      !₂[_, _, _] σ := LineKink.hasDerivAt_of_coords fun j => by
    fin_cases j
    exacts [hx, hy, hz]
  rw [hder.deriv, LinearIndependent.pair_iff]
  intro c d hcd
  have e0 := congrArg (fun p : Space => p 0) hcd
  have e1 := congrArg (fun p : Space => p 1) hcd
  have e2 := congrArg (fun p : Space => p 2) hcd
  simp [loopFamily, angleFrame] at e0 e1 e2
  have hc : c = 0 := by
    by_contra hc
    have hY := e1.resolve_left hc
    obtain ⟨t0, t1⟩ := LineKink.smoothTransition_mem s
    have hH : 0 ≤ deriv loopHeight σ := monotone_loopHeight.deriv_nonneg
    obtain ⟨hs0, hH0⟩ : smoothTransition s = 0 ∧ deriv loopHeight σ = 0 := by
      have hs0 : smoothTransition s = 0 := le_antisymm (by nlinarith) t0
      exact ⟨hs0, by simpa [hs0] using hY⟩
    -- where the height rests the strand is on the loop
    have hcomp : HasDerivAt loopHeight (deriv spreadHeight (runHeight σ) * deriv runHeight σ) σ :=
      (contDiff_spreadHeight.differentiable (by simp) _).hasDerivAt.comp σ (hd contDiff_runHeight)
    have hR0 : deriv runHeight σ = 0 :=
      (mul_eq_zero.1 (hcomp.deriv.symm.trans hH0)).resolve_left
        (one_pos.trans_le (deriv_spreadHeight_pos _)).ne'
    have hderR : deriv runHeight σ =
        deriv lowerArc (startPos σ) + deriv upperArc (finishPos σ) := by
      have h1 := (contDiff_lowerArc.differentiable (by simp) _).hasDerivAt.comp σ
        (((hasDerivAt_id' σ).add_const (1 / 4)).div_const loopWidth)
      have h2 := (contDiff_upperArc.differentiable (by simp) _).hasDerivAt.comp σ
        (((hasDerivAt_id' σ).sub_const (1 / 4)).div_const loopWidth)
      rw [show deriv runHeight σ = _ from ((h1.add h2).const_mul loopWidth).deriv]
      simp only [startPos, finishPos, loopWidth]
      ring
    obtain ⟨n1, -⟩ := deriv_arcs_nonneg (finishPos σ)
    obtain ⟨-, n2⟩ := deriv_arcs_nonneg (startPos σ)
    have hstart : -(1 / 2) ≤ startPos σ := by
      by_contra hcon
      have : deriv lowerArc (startPos σ) = 1 := by
        rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds (not_le.1 hcon))
          fun u hu => (arcs_of_le_neg_half (mem_Iio.1 hu).le).2).deriv_eq]
        exact deriv_id _
      linarith
    have hfinish : finishPos σ ≤ 1 / 2 := by
      by_contra hcon
      have : deriv upperArc (finishPos σ) = 1 := by
        rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds (not_le.1 hcon))
          fun u hu => (arcs_of_half_le (mem_Ioi.1 hu).le).1).deriv_eq]
        exact deriv_id _
      linarith
    obtain ⟨-, hb⟩ := abs_loopHeight_lt_eighth hstart hfinish
    have hb' : deriv (liftBump ∘ loopHeight) σ = 0 := by
      rw [deriv_comp σ (contDiff_liftBump.differentiable (by simp) _)
        (contDiff_loopHeight.differentiable (by simp) σ), hH0, mul_zero]
    have hT : deriv runAngle σ = 4 * π := by
      have hsum : HasDerivAt (fun u => runHeight u + runAngle u / (4 * π))
          (deriv runHeight σ + deriv runAngle σ / (4 * π)) σ :=
        (hd contDiff_runHeight).add (hdT.div_const _)
      rw [funext runHeight_add_runAngle, hR0, zero_add] at hsum
      have := hsum.unique ((hasDerivAt_id' σ).add_const (1 / 4))
      rwa [div_eq_one_iff_eq (by positivity)] at this
    -- the velocity along the loop is not radial
    rw [hb', hb] at e0 e2
    rw [loopAngle, hb] at e0 e2
    simp only [hT, mul_one, mul_zero, add_zero] at e0 e2
    rcases he with rfl | rfl <;>
    · simp only [one_mul, neg_mul, sin_add, cos_add, sin_pi_div_two, cos_pi_div_two, sin_neg,
        cos_neg] at e0 e2
      have hzero : c * (loopRadius σ * (4 * π)) = 0 := by
        first
          | linear_combination (-sin (runAngle σ)) * e0 - cos (runAngle σ) * e2 -
              c * (loopRadius σ * (4 * π)) * sin_sq_add_cos_sq (runAngle σ)
          | linear_combination (-sin (runAngle σ)) * e0 + cos (runAngle σ) * e2 -
              c * (loopRadius σ * (4 * π)) * sin_sq_add_cos_sq (runAngle σ)
      exact hc ((mul_eq_zero.1 hzero).resolve_right
        (mul_ne_zero (by linarith [(loopRadius_mem σ).1]) (by positivity)))
  refine ⟨hc, ?_⟩
  subst hc
  simp at e0 e2
  by_contra hd'
  exact angleFrame_ne_zero (loopAngle e) σ
    (Prod.ext (e0.resolve_left hd') (e2.resolve_left hd'))

/-- The smoothed strand moves by a family to a graph over the height. -/
theorem isLocalFamily_loopFamily {k : ℤ} (hk : k = 1 ∨ k = -1) :
    IsLocalFamily (loopFamily (k : ℝ)) := by
  have he : (k : ℝ) = 1 ∨ (k : ℝ) = -1 := by rcases hk with rfl | rfl <;> simp
  refine ⟨?_, fun s σ h => ?_, fun s σ h => ?_, injective_loopFamily he, independent_loopFamily he⟩
  · have hP := (contDiff_loopPos (e := (k : ℝ))).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hV := (isTurning_loopAngle (k := k)).isFrame.smooth.comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hY : ContDiff ℝ ∞ loopBlend :=
      LineKink.contDiff_mixed (contDiff_loopHeight.comp contDiff_snd) contDiff_snd
    refine ContDiff.prodMk ?_ ?_ <;> refine contDiff_euclidean.2 fun i => ?_
    · fin_cases i
      exacts [hP.fst, hY, hP.snd]
    · fin_cases i
      exacts [hV.fst, contDiff_const, hV.snd]
  · simp only [loopFamily, loopPos_of_far h, loopBlend_eq_self h,
      isTurning_loopAngle.isFrame.eq_vertical σ h, graphPt_zero_eq_axis, graphPt_frame_vertical]
  · refine graphPt_mem_modelBox.2 ⟨((isPath_loopPos he).mem_box σ).1, ?_,
      ((isPath_loopPos he).mem_box σ).2⟩
    exact LineKink.abs_mix_lt (LineKink.smoothTransition_mem s)
      ((abs_loopHeight_le h).trans_lt (by norm_num)) (h.trans_lt (by norm_num))

lemma memberSet_loopFamily_one (e : ℝ) :
    memberSet (loopFamily e) 1 = framedGraph (loopPos e) (angleFrame (loopAngle e)) := by
  simp [memberSet, framedGraph, loopFamily, loopBlend, smoothTransition.one]

end Canon.Skein.Encircling
