import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Stage

/-!
# The stages over the time of a birth and a straightening

At the straightening zero the stages lead from the zigzag at the time zero through its birth to
the vertical line at the time one.  At the straightening one they are the standard births with
the identity across.  Both ends in time keep their number of extrema all the way.

## Main definitions

* `TangleGeneral.DimensionOne.stageMix`, `stageCentre`, `stageFactor`, `stageFade`, `stageTilt`.
* `TangleGeneral.DimensionOne.stageAt`: the stage at a time and a straightening.

## Main results

* `TangleGeneral.DimensionOne.height_stageAt_one`: the standard births.
-/

open Real Set
open CobordismLow.Sites (pairProfile)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The weight of the cubic at a time and a straightening. -/
def stageMix (q : ℝ × ℝ) : ℝ :=
  1 - (1 - smoothTransition (3 * q.1)) * (1 - smoothTransition (2 * q.2))

/-- The squared critical point. -/
def stageCentre (q : ℝ × ℝ) : ℝ :=
  (1 - smoothTransition (2 * q.2 - 1)) * ((1 - smoothTransition (3 * q.1 - 1)) * (9 / 16) +
      smoothTransition (3 * q.1 - 1) * (-(1 / 16))) +
    smoothTransition (2 * q.2 - 1) * (1 - 2 * q.1)

/-- The factor of the cubic. -/
def stageFactor (q : ℝ × ℝ) : ℝ :=
  (1 + smoothTransition (2 * q.2 - 1)) / 4

/-- The weight of the ramp. -/
def stageFade (q : ℝ × ℝ) : ℝ :=
  1 - smoothTransition (2 * q.2)

/-- The factor of the horizontal coordinate: the time left, before the straightening. -/
def stageSpan (q : ℝ × ℝ) : ℝ :=
  (1 - q.1) * (1 - smoothTransition (2 * q.2)) + smoothTransition (2 * q.2)

/-- The slope of the line. -/
def stageTilt (q : ℝ × ℝ) : ℝ :=
  smoothTransition (2 * q.2) *
    ((1 - smoothTransition (2 * q.2 - 1)) / 8 + smoothTransition (2 * q.2 - 1))

/-- The numbers of the stages are smooth. -/
theorem contDiff_stage : ContDiff ℝ ∞ stageMix ∧ ContDiff ℝ ∞ stageCentre ∧
    ContDiff ℝ ∞ stageFactor ∧ ContDiff ℝ ∞ stageFade ∧ ContDiff ℝ ∞ stageTilt ∧
    ContDiff ℝ ∞ stageSpan := by
  have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ smoothTransition (3 * q.1) :=
    smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
  have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ smoothTransition (3 * q.1 - 1) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have h₄ : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ smoothTransition (2 * q.2) :=
    smoothTransition.contDiff.comp (contDiff_const.mul contDiff_snd)
  have h₅ : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ smoothTransition (2 * q.2 - 1) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  exact ⟨contDiff_const.sub ((contDiff_const.sub h₁).mul (contDiff_const.sub h₄)),
    ((contDiff_const.sub h₅).mul (((contDiff_const.sub h₂).mul contDiff_const).add
      (h₂.mul contDiff_const))).add (h₅.mul (contDiff_const.sub
        (contDiff_const.mul contDiff_fst))),
    (contDiff_const.add h₅).div_const 4,
    contDiff_const.sub h₄, h₄.mul (((contDiff_const.sub h₅).div_const 8).add h₅),
    ((contDiff_const.sub contDiff_fst).mul (contDiff_const.sub h₄)).add h₄⟩

/-- **The stage at a time and a straightening.** -/
def stageAt (t : Icc (0 : ℝ) 1) (w : ℝ) : ZigStage where
  mix := stageMix (t, w)
  centre := stageCentre (t, w)
  factor := stageFactor (t, w)
  fade := stageFade (t, w)
  tilt := stageTilt (t, w)
  span := stageSpan (t, w)
  isParams := by
    have a₀ := smoothTransition.nonneg (3 * (t : ℝ))
    have a₁ := smoothTransition.le_one (3 * (t : ℝ))
    have b₀ := smoothTransition.nonneg (2 * w)
    have b₁ := smoothTransition.le_one (2 * w)
    have c₀ := smoothTransition.nonneg (3 * (t : ℝ) - 1)
    have c₁ := smoothTransition.le_one (3 * (t : ℝ) - 1)
    have d₀ := smoothTransition.nonneg (2 * w - 1)
    have d₁ := smoothTransition.le_one (2 * w - 1)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h ↦ ?_⟩
    · simp only [stageMix]; nlinarith
    · simp only [stageMix]; nlinarith
    · simp only [stageCentre]; nlinarith [t.2.1, t.2.2]
    · simp only [stageCentre]; nlinarith [t.2.1, t.2.2]
    · simp only [stageFactor]; linarith
    · simp only [stageFactor]; linarith
    · simp only [stageMix] at h
      have ha : smoothTransition (3 * (t : ℝ)) < 1 := by
        by_contra hn; nlinarith [le_antisymm a₁ (not_lt.1 hn)]
      have hb : smoothTransition (2 * w) < 1 := by
        by_contra hn; nlinarith [le_antisymm b₁ (not_lt.1 hn)]
      have ht : 3 * (t : ℝ) - 1 ≤ 0 := by
        by_contra hn
        exact ha.ne (smoothTransition.one_of_one_le (by linarith))
      have hw : 2 * w - 1 ≤ 0 := by
        by_contra hn
        exact hb.ne (smoothTransition.one_of_one_le (by linarith))
      simp [stageCentre, smoothTransition.zero_of_nonpos ht, smoothTransition.zero_of_nonpos hw]
  fade_mem := ⟨sub_nonneg.2 (smoothTransition.le_one _),
    sub_le_self _ (smoothTransition.nonneg _)⟩
  tilt_nonneg := by
    have := smoothTransition.nonneg (2 * w)
    have := smoothTransition.nonneg (2 * w - 1)
    have := smoothTransition.le_one (2 * w - 1)
    exact mul_nonneg (by assumption) (by linarith)
  span_mem := by
    have := smoothTransition.nonneg (2 * w)
    have := smoothTransition.le_one (2 * w)
    constructor <;> simp only [stageSpan] <;> nlinarith [t.2.1, t.2.2]
  le_span h := by
    have b₀ := smoothTransition.nonneg (2 * w)
    have b₁ := smoothTransition.le_one (2 * w)
    have ha : smoothTransition (3 * (t : ℝ)) < 1 := by
      simp only [stageMix] at h
      by_contra hn
      nlinarith [le_antisymm (smoothTransition.le_one (3 * (t : ℝ))) (not_lt.1 hn)]
    have ht : (t : ℝ) ≤ 1 / 3 := by
      by_contra hn
      exact ha.ne (smoothTransition.one_of_one_le (by linarith))
    simp only [stageSpan]
    nlinarith [mul_le_mul_of_nonneg_right (show 2 / 3 ≤ 1 - (t : ℝ) by linarith)
      (sub_nonneg.2 b₁)]
  crosses := by
    rcases (smoothTransition.nonneg (2 * w)).eq_or_lt with hV | hV
    · rcases t.2.2.eq_or_lt with ht | ht
      · right
        have hw : 2 * w - 1 ≤ 0 := by
          linarith [smoothTransition.zero_iff_nonpos.1 hV.symm]
        rw [ht]
        simp [stageMix, stageCentre, smoothTransition.zero_of_nonpos hw,
          smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 by norm_num),
          smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)]
      · left
        simp [stageSpan, stageFade, stageTilt, ← hV, ht]
    · left
      refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2)
        (sub_nonneg.2 (smoothTransition.le_one _))) hV, add_pos_of_nonneg_of_pos
        (sub_nonneg.2 (smoothTransition.le_one _)) (mul_pos hV ?_)⟩
      linarith [smoothTransition.nonneg (2 * w - 1), smoothTransition.le_one (2 * w - 1)]

/-- Before the straightening there is no line part, and the span is the time left. -/
theorem stageAt_straight_zero (t : Icc (0 : ℝ) 1) :
    (stageAt t 0).tilt = 0 ∧ (stageAt t 0).fade = 1 ∧ (stageAt t 0).span = 1 - t := by
  simp [stageAt, stageTilt, stageFade, stageSpan]

/-- Before the straightening the factor is a quarter and the squared critical point at least
`-1/16`. -/
theorem centre_stageAt_zero (t : Icc (0 : ℝ) 1) :
    (stageAt t 0).factor = 1 / 4 ∧ (stageAt t 0).centre ∈ Icc (-(1 / 16) : ℝ) 1 := by
  have h : smoothTransition (2 * (0 : ℝ) - 1) = 0 :=
    smoothTransition.zero_of_nonpos (by norm_num)
  have c₀ := smoothTransition.nonneg (3 * (t : ℝ) - 1)
  have c₁ := smoothTransition.le_one (3 * (t : ℝ) - 1)
  refine ⟨by simp only [stageAt, stageFactor, h]; norm_num, ?_⟩
  simp only [stageAt, stageCentre, h]
  constructor <;> linarith

/-- **The standard births.** -/
theorem height_stageAt_one (t : Icc (0 : ℝ) 1) (τ : ℝ) :
    (stageAt t 1).height τ = pairProfile t τ ∧ (stageAt t 1).across τ = τ := by
  have h₁ : smoothTransition (2 * (1 : ℝ)) = 1 := smoothTransition.one_of_one_le (by norm_num)
  have h₂ : smoothTransition (2 * (1 : ℝ) - 1) = 1 := smoothTransition.one_of_one_le (by norm_num)
  constructor
  · simp only [stageAt, ZigStage.height, zigMix, stageMix, stageCentre, stageFactor, h₁, h₂,
      pairProfile]
    ring
  · simp only [stageAt, ZigStage.across, ZigStage.cross, stageMix, stageFade, stageTilt,
      stageSpan, h₁, h₂]
    ring

/-- The centre at the time zero is positive, at the time one negative. -/
theorem stageCentre_ends (w : ℝ) : 0 < stageCentre (0, w) ∧ stageCentre (1, w) < 0 := by
  have d₀ := smoothTransition.nonneg (2 * w - 1)
  have d₁ := smoothTransition.le_one (2 * w - 1)
  simp only [stageCentre,
    smoothTransition.zero_of_nonpos (show 3 * (0 : ℝ) - 1 ≤ 0 by norm_num),
    smoothTransition.one_of_one_le (show 1 ≤ 3 * (1 : ℝ) - 1 by norm_num)]
  constructor <;> linarith

end TangleGeneral.DimensionOne
