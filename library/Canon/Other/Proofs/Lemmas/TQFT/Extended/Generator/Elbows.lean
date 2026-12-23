import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ArcsTools
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.LineComp

/-!
# Elbows on the line

The evaluation is the band of a function falling from `1` to `-1` within one unit of time, the
coevaluation that of its negative. Their two composites are bands too, and each elbow is made of
arcs.

## Main definitions

* `Bord2.elbowFn`, `Bord2.capProfile`, `Bord2.cupProfile`.
* `Bord2.evaluation a`, `Bord2.coevaluation a`: the elbows.

## Main results

* `Bord2.evaluation_comp_coevaluation`, `Bord2.coevaluation_comp_evaluation`.
* `Bord2.isArcs_evaluation`, `Bord2.isArcs_coevaluation`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open Real (smoothTransition)

/-- A function falling from `1` to `-1` between the times `1 / 4` and `3 / 4`. -/
def elbowFn (t : ℝ) : ℝ := 1 - 2 * smoothTransition (2 * t - 1 / 2)

theorem contDiff_elbowFn : ContDiff ℝ ∞ elbowFn :=
  contDiff_const.sub (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem elbowFn_of_le {t : ℝ} (h : t ≤ 1 / 4) : elbowFn t = 1 := by
  rw [elbowFn, smoothTransition.zero_of_nonpos (show 2 * t - 1 / 2 ≤ 0 by linarith)]
  norm_num

theorem elbowFn_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : elbowFn t = -1 := by
  rw [elbowFn, smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 1 / 2 by linarith)]
  norm_num

theorem elbowFn_mem_Icc (t : ℝ) : elbowFn t ∈ Icc (-1 : ℝ) 1 := by
  have h1 := smoothTransition.nonneg (2 * t - 1 / 2)
  have h2 := smoothTransition.le_one (2 * t - 1 / 2)
  constructor <;> unfold elbowFn <;> linarith

theorem elbowFn_eq_zero_iff {t : ℝ} : elbowFn t = 0 ↔ t = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
      constructor <;> by_contra! hc
      · rw [elbowFn_of_le hc] at h; norm_num at h
      · rw [elbowFn_of_ge hc] at h; norm_num at h
    have e : smoothTransition (2 * t - 1 / 2) = smoothTransition (1 / 2) := by
      rw [smoothTransition_half]
      unfold elbowFn at h
      linarith
    have := smoothTransition_strictMonoOn.injOn ⟨by linarith [h1.1], by linarith [h1.2]⟩
      ⟨by norm_num, by norm_num⟩ e
    linarith
  · subst h
    norm_num [elbowFn, smoothTransition_half]

theorem hasDerivAt_elbowFn_half : HasDerivAt elbowFn (-8) (1 / 2) := by
  have h1 := (smoothTransition_hasDerivAt_half.comp_of_eq (1 / 2)
    (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).sub_const (1 / 2)) (by norm_num)).const_mul 2
  exact (h1.const_sub 1).congr_deriv (by norm_num)

/-- The evaluation followed by the coevaluation, as a band. -/
def capCupFn (t : ℝ) : ℝ := elbowFn t - elbowFn (t - 1) + 1

/-- The coevaluation followed by the evaluation, as a band. -/
def cupCapFn (t : ℝ) : ℝ := -elbowFn t + elbowFn (t - 1) - 1

theorem contDiff_elbowFn_shift (c : ℝ) : ContDiff ℝ ∞ fun t ↦ elbowFn (t - c) :=
  contDiff_elbowFn.comp (contDiff_id.sub contDiff_const)

theorem contDiff_capCupFn : ContDiff ℝ ∞ capCupFn :=
  (contDiff_elbowFn.sub (contDiff_elbowFn_shift 1)).add contDiff_const

theorem cupCapFn_eq (t : ℝ) : cupCapFn t = -capCupFn t := by
  unfold cupCapFn capCupFn
  ring

theorem contDiff_cupCapFn : ContDiff ℝ ∞ cupCapFn := by
  rw [funext cupCapFn_eq]
  exact contDiff_capCupFn.neg

theorem capCupFn_of_le {t : ℝ} (h : t ≤ 5 / 4) : capCupFn t = elbowFn t := by
  rw [capCupFn, elbowFn_of_le (show t - 1 ≤ 1 / 4 by linarith)]
  ring

theorem capCupFn_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : capCupFn t = -elbowFn (t - 1) := by
  rw [capCupFn, elbowFn_of_ge h]
  ring

theorem capCupFn_mem_Icc (t : ℝ) : capCupFn t ∈ Icc (-1 : ℝ) 1 := by
  rcases le_total t 1 with h | h
  · rw [capCupFn_of_le (by linarith)]
    exact elbowFn_mem_Icc t
  · rw [capCupFn_of_ge (by linarith)]
    obtain ⟨h₁, h₂⟩ := elbowFn_mem_Icc (t - 1)
    constructor <;> linarith

theorem deriv_capCupFn_ne_zero {t : ℝ} (h : capCupFn t = 0) : deriv capCupFn t ≠ 0 := by
  rcases le_or_gt t 1 with ht | ht
  · rw [capCupFn_of_le (by linarith), elbowFn_eq_zero_iff] at h
    subst h
    rw [(hasDerivAt_elbowFn_half.congr_of_eventuallyEq ((eventually_lt_nhds
      (show (1 / 2 : ℝ) < 5 / 4 by norm_num)).mono fun s hs ↦ capCupFn_of_le hs.le)).deriv]
    norm_num
  · rw [capCupFn_of_ge (by linarith), neg_eq_zero, elbowFn_eq_zero_iff] at h
    have h2 := ((hasDerivAt_elbowFn_half.comp_of_eq t ((hasDerivAt_id' t).sub_const 1) h.symm).neg
      ).congr_of_eventuallyEq ((eventually_gt_nhds (show 3 / 4 < t by linarith)).mono
        fun s hs ↦ capCupFn_of_ge hs.le)
    rw [h2.deriv]
    norm_num

/-- The profile of the evaluation. -/
def capProfile : CurveProfile pairFn emptyFn :=
  .ofBand elbowFn 1 zero_le_one contDiff_elbowFn
    (fun t h ↦ by rw [elbowFn_eq_zero_iff.1 h, hasDerivAt_elbowFn_half.deriv]; norm_num)
    (fun t ↦ (elbowFn_mem_Icc t).2)
    ⟨1 / 4, by norm_num, fun t y h ↦ by simp [band, pairFn, elbowFn_of_le h.le],
      fun t y h ↦ by simp [band, emptyFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith)]⟩

/-- The profile of the coevaluation. -/
def cupProfile : CurveProfile emptyFn pairFn :=
  .ofBand (fun t ↦ -elbowFn t) 1 zero_le_one contDiff_elbowFn.neg
    (fun t h ↦ by
      rw [neg_eq_zero] at h
      rw [elbowFn_eq_zero_iff.1 h, hasDerivAt_elbowFn_half.fun_neg.deriv]
      norm_num)
    (fun t ↦ neg_le.1 (elbowFn_mem_Icc t).1)
    ⟨1 / 4, by norm_num, fun t y h ↦ by simp [band, emptyFn, elbowFn_of_le h.le],
      fun t y h ↦ by simp [band, pairFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith)]⟩

/-- The profile of the evaluation followed by the coevaluation. -/
def capCupProfile : CurveProfile pairFn pairFn :=
  .ofBand capCupFn 2 zero_le_two contDiff_capCupFn (fun _ ↦ deriv_capCupFn_ne_zero)
    (fun t ↦ (capCupFn_mem_Icc t).2)
    ⟨1 / 4, by norm_num, fun t y h ↦ by
        simp [band, pairFn, capCupFn_of_le (show t ≤ 5 / 4 by linarith), elbowFn_of_le h.le],
      fun t y h ↦ by
        simp [band, pairFn, capCupFn_of_ge (show 3 / 4 ≤ t by linarith),
          elbowFn_of_ge (show 3 / 4 ≤ t - 1 by linarith)]⟩

/-- The profile of the coevaluation followed by the evaluation. -/
def cupCapProfile : CurveProfile emptyFn emptyFn :=
  .ofBand cupCapFn 2 zero_le_two contDiff_cupCapFn
    (fun t h ↦ by
      rw [show cupCapFn = fun s ↦ -capCupFn s from funext cupCapFn_eq, deriv.fun_neg, neg_ne_zero]
      exact deriv_capCupFn_ne_zero (by rwa [cupCapFn_eq, neg_eq_zero] at h))
    (fun t ↦ by rw [cupCapFn_eq]; linarith [(capCupFn_mem_Icc t).1])
    ⟨1 / 4, by norm_num, fun t y h ↦ by
        simp [band, emptyFn, cupCapFn_eq, capCupFn_of_le (show t ≤ 5 / 4 by linarith),
          elbowFn_of_le h.le],
      fun t y h ↦ by
        simp [band, emptyFn, cupCapFn_eq, capCupFn_of_ge (show 3 / 4 ≤ t by linarith),
          elbowFn_of_ge (show 3 / 4 ≤ t - 1 by linarith)]⟩

variable {ε : Type*} [InvolutiveNeg ε] (a : ε)

/-- The evaluation: the elbow from two opposite points to the empty object. -/
def evaluation : MooreBordism ((BordismPoints.point a).disjUnion (BordismPoints.point (-a)))
    BordismPoints.empty :=
  capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a))

/-- The coevaluation: the elbow from the empty object to two opposite points. -/
def coevaluation : MooreBordism BordismPoints.empty
    ((BordismPoints.point a).disjUnion (BordismPoints.point (-a))) :=
  cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a)

theorem evaluation_comp_coevaluation : (evaluation a).comp (coevaluation a) =
    capCupProfile.bordism (isLineEnd_pair a) (isLineEnd_pair a) :=
  capProfile.bordism_comp cupProfile capCupProfile (isLineEnd_pair a) (isLineEnd_empty (-a))
    (isLineEnd_pair a) one_add_one_eq_two ⟨1 / 4, by norm_num,
      fun t y h ↦ congrArg SignType.sign (congrArg ((2 * y - 1) ^ 2 - ·)
        (capCupFn_of_le (show t ≤ 5 / 4 by simp [capProfile, CurveProfile.ofBand] at h; linarith))),
      fun t y h ↦ congrArg SignType.sign (congrArg ((2 * y - 1) ^ 2 - ·)
        (capCupFn_of_ge (show 3 / 4 ≤ t by simp [capProfile, CurveProfile.ofBand] at h; linarith)))⟩

theorem coevaluation_comp_evaluation : (coevaluation a).comp (evaluation a) =
    cupCapProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_empty (-a)) :=
  cupProfile.bordism_comp capProfile cupCapProfile (isLineEnd_empty (-a)) (isLineEnd_pair a)
    (isLineEnd_empty (-a)) one_add_one_eq_two ⟨1 / 4, by norm_num,
      fun t y h ↦ congrArg SignType.sign (congrArg ((2 * y - 1) ^ 2 - ·)
        (by rw [cupCapFn_eq, capCupFn_of_le (show t ≤ 5 / 4 by
          simp [cupProfile, CurveProfile.ofBand] at h; linarith)])),
      fun t y h ↦ congrArg SignType.sign (congrArg ((2 * y - 1) ^ 2 - ·)
        (by rw [cupCapFn_eq, capCupFn_of_ge (show 3 / 4 ≤ t by
          simp [cupProfile, CurveProfile.ofBand] at h; linarith), neg_neg]; rfl))⟩

theorem subsingleton_band_critical {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : {t | g t = 0}.Subsingleton) :
    {x | band g x = 0 ∧ fderiv ℝ (band g) x (0, 1) = 0}.Subsingleton := by
  have key : ∀ x, band g x = 0 → fderiv ℝ (band g) x (0, 1) = 0 → x.2 = 1 / 2 ∧ g x.1 = 0 := by
    intro x hx hd
    rw [(hasFDerivAt_band hg x).fderiv] at hd
    simp at hd
    refine ⟨by linarith, ?_⟩
    simpa [band, show 2 * x.2 - 1 = 0 by linarith] using hx
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  exact Prod.ext (h (key x hx hx').2 (key y hy hy').2)
    ((key x hx hx').1.trans (key y hy hy').1.symm)

theorem isArcs_evaluation : (evaluation a).IsArcs :=
  capProfile.isArcs_bordism _ _ (subsingleton_band_critical contDiff_elbowFn fun _ hs _ ht ↦
    (elbowFn_eq_zero_iff.1 hs).trans (elbowFn_eq_zero_iff.1 ht).symm)

theorem isArcs_coevaluation : (coevaluation a).IsArcs :=
  cupProfile.isArcs_bordism _ _ (subsingleton_band_critical contDiff_elbowFn.neg fun _ hs _ ht ↦
    (elbowFn_eq_zero_iff.1 (neg_eq_zero.1 hs)).trans
      (elbowFn_eq_zero_iff.1 (neg_eq_zero.1 ht)).symm)

end Canon.Bord2
