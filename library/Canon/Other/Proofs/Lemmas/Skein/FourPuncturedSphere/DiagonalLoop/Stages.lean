import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.DiagonalLoop.Radial

/-!
# The stages from the diagonal loop to a figure eight

In stretched coordinates `(u, w)` and a height, the curves of the stages are
`u = p C + c S`, a height increasing in `C`, and any `w`, where `C` and `S` are the cosine and the
sine of `2πt`. They begin at the loop at height `ε` about the ends `(-1, -1)` and `(1, 1)`, seen in
the coordinates of the handlebody, and end at the figure eight with a framing that turns once.

## Main results

* `Canon.Skein.TwicePuncturedDisc.DiagonalLoop.isStage_first` and the stages after it.
* `Canon.Skein.TwicePuncturedDisc.DiagonalLoop.IsStage.link`
-/

noncomputable section

open scoped ContDiff
open Real Set Function
open Canon.Skein.Closure (sn cn sn_add_one cn_add_one contDiff_sn contDiff_cn hasDerivAt_sn
  hasDerivAt_cn sn_sq_add_cn_sq exists_eq_add_int)

namespace Canon.Skein.TwicePuncturedDisc.DiagonalLoop

private abbrev Pt := (ℝ × ℝ) × ℝ

/-- A curve and a framing in stretched coordinates that give a link in the thickened disc. -/
structure IsStage (V F : ℝ → Pt) : Prop where
  smooth : ContDiff ℝ ∞ V
  smooth_framing : ContDiff ℝ ∞ F
  mem : ∀ t, V t ∈ stretchedRegion
  periodic : Periodic V 1
  periodic_framing : Periodic F 1
  injective : ∀ s t, V s = V t → ∃ k : ℤ, t = s + k
  independent : ∀ t, LinearIndependent ℝ ![deriv V t, F t]

lemma IsStage.isDiscSpaceLink {V F : ℝ → Pt} (h : IsStage V F) :
    IsDiscSpaceLink (n := 1) (fun _ t => shrinkSpace 0 (V t))
      fun _ t => fderiv ℝ (shrinkSpace 0) (V t) (F t) :=
  isDiscSpaceLink_shrink h.smooth h.smooth_framing h.mem h.periodic h.periodic_framing h.injective
    h.independent

/-- The link of a stage. -/
abbrev IsStage.link {V F : ℝ → Pt} (h : IsStage V F) := h.isDiscSpaceLink.link

/-- A smooth family of stages gives an isotopy. -/
lemma IsStage.isIsotopic {V F V' F' : ℝ → Pt} (h : IsStage V F) (h' : IsStage V' F')
    (W H : ℝ → ℝ → Pt) (hW : ContDiff ℝ ∞ (uncurry W)) (hH : ContDiff ℝ ∞ (uncurry H))
    (hstage : ∀ l ∈ Icc (0 : ℝ) 1, IsStage (W l) (H l)) (start : ∀ t, W 0 t = V t ∧ H 0 t = F t)
    (finish : ∀ t, W 1 t = V' t ∧ H 1 t = F' t) : h.link.IsIsotopic h'.link := by
  obtain ⟨hW', hH'⟩ := contDiff_shrink_comp (l := fun _ : ℝ × ℝ => (0 : ℝ)) contDiff_const hW hH
  exact h.isDiscSpaceLink.isIsotopic h'.isDiscSpaceLink (fun _ q => shrinkSpace 0 (W q.1 q.2))
    (fun _ q => fderiv ℝ (shrinkSpace 0) (W q.1 q.2) (H q.1 q.2)) (fun _ => hW') (fun _ => hH')
    (fun l hl => (hstage l hl).isDiscSpaceLink)
    (fun _ t => by simp [(start t).1, (start t).2])
    (fun _ t => by simp [(finish t).1, (finish t).2])

/-- The point at `u = p C + c S`. -/
def stagePt (p c : ℝ) (w z : ℝ → ℝ) (t : ℝ) : Pt := ((p * cn t + c * sn t, w t), z t)

lemma hasDerivAt_stagePt (p c : ℝ) {w z : ℝ → ℝ} {w' z' t : ℝ} (hw : HasDerivAt w w' t)
    (hz : HasDerivAt z z' t) : HasDerivAt (stagePt p c w z)
      ((2 * π * (c * cn t - p * sn t), w'), z') t := by
  refine ((HasDerivAt.congr_deriv (((hasDerivAt_cn t).const_mul p).add
    ((hasDerivAt_sn t).const_mul c)) ?_).prodMk hw).prodMk hz
  ring

/-- A curve whose height increases with `C` is a stage, with independent membership and framing
conditions. -/
lemma isStage_stagePt {p c : ℝ} (hc : c ≠ 0) {w z : ℝ → ℝ} {F : ℝ → Pt} (g : ℝ → ℝ)
    (hg : StrictMono g) (hz : ∀ t, z t = g (cn t)) (hws : ContDiff ℝ ∞ w) (hzs : ContDiff ℝ ∞ z)
    (hwp : Periodic w 1) (hF : ContDiff ℝ ∞ F) (hFp : Periodic F 1)
    (hmem : ∀ t, z t ∈ Ioo (0 : ℝ) 1) (hoff : ∀ t, (p * cn t + c * sn t) ^ 2 = 1 → w t ≠ 0)
    (hind : ∀ t, LinearIndependent ℝ ![deriv (stagePt p c w z) t, F t]) :
    IsStage (stagePt p c w z) F where
  smooth := (((contDiff_const.mul contDiff_cn).add (contDiff_const.mul contDiff_sn)).prodMk
    hws).prodMk hzs
  smooth_framing := hF
  mem t := ⟨(em ((p * cn t + c * sn t) ^ 2 = 1)).elim (fun h => .inr (hoff t h)) .inl, hmem t⟩
  periodic t := by simp [stagePt, cn_add_one, sn_add_one, hwp t, hz]
  periodic_framing := hFp
  injective s t h := by
    simp only [stagePt, Prod.mk.injEq, hz] at h
    have e := hg.injective h.2
    rw [e, add_right_inj] at h
    exact exists_eq_add_int (mul_left_cancel₀ hc h.1.1) e
  independent := hind

/-! ### The stages -/

/-- The height `1/2 + C/4`. -/
def linearHeight (t : ℝ) : ℝ := 1 / 2 + cn t / 4

lemma linearHeight_mem (t : ℝ) : linearHeight t ∈ Ioo (0 : ℝ) 1 := by
  have h := abs_le.1 (abs_cos_le_one (2 * π * t))
  constructor <;> (unfold linearHeight cn; linarith [h.1, h.2])

lemma hasDerivAt_linearHeight (t : ℝ) :
    HasDerivAt linearHeight (-(π * sn t) / 2) t :=
  (((hasDerivAt_cn t).div_const 4).const_add (1 / 2)).congr_deriv (by ring)

lemma strictMono_linearHeight : StrictMono fun x : ℝ => 1 / 2 + x / 4 := fun a b h => by
  simp only
  linarith

/-- The squared cosine, shifted to vanish where the loop passes its two ends. -/
def squareShift (t : ℝ) : ℝ := 25 / 16 * cn t ^ 2 - 1

lemma hasDerivAt_squareShift (t : ℝ) :
    HasDerivAt squareShift (-(25 / 4 * π * (sn t * cn t))) t :=
  ((((hasDerivAt_cn t).pow 2).const_mul (25 / 16)).sub_const 1).congr_deriv (by norm_num; ring)

/-- The framing `(0, 1, -C)`. -/
def levelFraming (t : ℝ) : Pt := ((0, 1), -cn t)

lemma contDiff_levelFraming : ContDiff ℝ ∞ levelFraming :=
  (contDiff_const.prodMk contDiff_const).prodMk contDiff_cn.neg

/-- The width in `x` of the loop, in the straightened coordinate. -/
def startWidth (ε : ℝ) : ℝ := 5 / 4 * √(1 - ε ^ 2)

/-- The shear of the straightening at height `ε`. -/
def startShear (ε : ℝ) : ℝ := -(ε / (1 - ε ^ 2))

/-- The first curve's second coordinate, blended with `squareShift`. -/
def firstW (ε l t : ℝ) : ℝ :=
  (1 - l) * (1 / 2 * log ((startWidth ε * cn t) ^ 2 + ε ^ 2)) + l * squareShift t

/-- The first curve's height, blended with `linearHeight`. -/
def firstHeight (ε l t : ℝ) : ℝ :=
  (1 - l) * (1 / 2 + arctan (startWidth ε * cn t / ε) / π) + l * linearHeight t

/-- The first framing, blended with `levelFraming`. -/
def firstFraming (ε l t : ℝ) : Pt :=
  ((0, (1 - l) * ((startShear ε * (startWidth ε * cn t) ^ 2 + ε) /
      ((startWidth ε * cn t) ^ 2 + ε ^ 2)) + l),
    (1 - l) * (startWidth ε * cn t * (ε * startShear ε - 1) /
      (π * ((startWidth ε * cn t) ^ 2 + ε ^ 2))) - l * cn t)

/-- The first stage. -/
def firstCurve (ε l : ℝ) : ℝ → Pt := stagePt (5 / 4) (1 / 2) (firstW ε l) (firstHeight ε l)

variable {ε : ℝ}

lemma denom_pos (hε : ε ≠ 0) (x : ℝ) : 0 < x ^ 2 + ε ^ 2 := by positivity

lemma startWidth_sq (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) :
    startWidth ε ^ 2 = 25 / 16 * (1 - ε ^ 2) := by
  rw [startWidth, mul_pow, sq_sqrt (by nlinarith [hε.1, hε.2])]
  norm_num

lemma startWidth_pos (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) : 0 < startWidth ε :=
  mul_pos (by norm_num) (sqrt_pos.2 (by nlinarith [hε.1, hε.2]))

lemma contDiff_first (hε : ε ≠ 0) :
    (ContDiff ℝ ∞ fun q : ℝ × ℝ => firstW ε q.1 q.2) ∧
    (ContDiff ℝ ∞ fun q : ℝ × ℝ => firstHeight ε q.1 q.2) ∧
    ContDiff ℝ ∞ fun q : ℝ × ℝ => firstFraming ε q.1 q.2 := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => cn q.2 := contDiff_cn.comp contDiff_snd
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => startWidth ε * cn q.2 := contDiff_const.mul hc
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => (startWidth ε * cn q.2) ^ 2 + ε ^ 2 :=
    (hx.pow 2).add contDiff_const
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - q.1 := contDiff_const.sub contDiff_fst
  refine ⟨?_, ?_, ?_⟩
  · exact (h1.mul (contDiff_const.mul (hd.log fun q => (denom_pos hε _).ne'))).add
      (contDiff_fst.mul ((contDiff_const.mul (hc.pow 2)).sub contDiff_const))
  · exact (h1.mul (contDiff_const.add
      ((Real.contDiff_arctan.comp (hx.div_const ε)).div_const π))).add
      (contDiff_fst.mul (contDiff_const.add (hc.div_const 4)))
  · exact (contDiff_const.prodMk ((h1.mul (((contDiff_const.mul (hx.pow 2)).add contDiff_const).div
      hd fun q => (denom_pos hε _).ne')).add contDiff_fst)).prodMk
      ((h1.mul ((hx.mul contDiff_const).div (contDiff_const.mul hd) fun q =>
        (mul_pos pi_pos (denom_pos hε _)).ne')).sub (contDiff_fst.mul hc))

lemma startShear_mem (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) : startShear ε ∈ Icc (-(1 / 2) : ℝ) 0 := by
  rw [startShear, mem_Icc, neg_le_neg_iff, neg_nonpos, div_le_iff₀ (by nlinarith [hε.1, hε.2])]
  exact ⟨by nlinarith [hε.1, hε.2], div_nonneg hε.1.le (by nlinarith [hε.1, hε.2])⟩

/-- Where the velocity in `u` vanishes the minor of the other two coordinates has one sign. -/
lemma first_minor_eq (l a v C S : ℝ) (hε : ε ≠ 0) :
    ((1 - l) * (1 / 2 * (2 * (a * C) * (a * -(2 * π * S)) / ((a * C) ^ 2 + ε ^ 2))) +
        l * -(25 / 4 * π * (S * C))) *
      ((1 - l) * (a * C * (ε * v - 1) / (π * ((a * C) ^ 2 + ε ^ 2))) - l * C) -
      ((1 - l) * (1 / (1 + (a * C / ε) ^ 2) * (a * -(2 * π * S) / ε) / π) + l * (-(π * S) / 2)) *
        ((1 - l) * ((v * (a * C) ^ 2 + ε) / ((a * C) ^ 2 + ε ^ 2)) + l) =
      2 * π * S / ((a * C) ^ 2 + ε ^ 2) * ((1 - l) ^ 2 * (a / π) + l * (1 - l) *
        ((a * C) ^ 2 * (1 + v / 4) + ε / 4 + 25 / 8 * a * (1 - ε * v) * C ^ 2 / π + a * ε / π) +
          l ^ 2 * ((a * C) ^ 2 + ε ^ 2) * (25 / 8 * C ^ 2 + 1 / 4)) := by
  have hd := (denom_pos hε (a * C)).ne'
  have : 1 + (a * C / ε) ^ 2 = ((a * C) ^ 2 + ε ^ 2) / ε ^ 2 := by
    field_simp
    ring
  rw [this]
  field_simp
  ring

/-- The first framings are independent of the velocities. -/
lemma independent_first (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) {l t : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (ha : 0 < startWidth ε) (hC : sn t ^ 2 + cn t ^ 2 = 1) :
    LinearIndependent ℝ ![((2 * π * (1 / 2 * cn t - 5 / 4 * sn t),
        (1 - l) * (1 / 2 * (2 * (startWidth ε * cn t) * (startWidth ε * -(2 * π * sn t)) /
          ((startWidth ε * cn t) ^ 2 + ε ^ 2))) + l * -(25 / 4 * π * (sn t * cn t))),
        (1 - l) * (1 / (1 + (startWidth ε * cn t / ε) ^ 2) *
          (startWidth ε * -(2 * π * sn t) / ε) / π) + l * (-(π * sn t) / 2)),
      firstFraming ε l t] := by
  obtain ⟨hv₁, hv₂⟩ := startShear_mem hε
  obtain ⟨hl0, hl1⟩ := hl
  refine independent_of_minor ?_
  simp only [firstFraming]
  have hd := denom_pos hε.1.ne' (startWidth ε * cn t)
  by_cases hu : 1 / 2 * cn t - 5 / 4 * sn t = 0
  · have hS : sn t ≠ 0 := fun h => by
      rw [h] at hu hC
      nlinarith
    refine .inr (.inr ?_)
    rw [first_minor_eq l _ _ _ _ hε.1.ne']
    refine mul_ne_zero (div_ne_zero (mul_ne_zero two_pi_pos.ne' hS) hd.ne') (ne_of_gt ?_)
    have hε0 := hε.1.le
    have ha0 := ha.le
    have h1 : 0 ≤ 1 + startShear ε / 4 := by linarith
    have h2 : 0 ≤ 1 - ε * startShear ε := by nlinarith
    have h3 : 0 ≤ l * (1 - l) := mul_nonneg hl0 (by linarith)
    rcases hl0.eq_or_lt with rfl | h
    · have := div_pos ha pi_pos
      linarith
    · positivity
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, -⟩ := hcon
    have hp : 2 * π * (1 / 2 * cn t - 5 / 4 * sn t) ≠ 0 := mul_ne_zero two_pi_pos.ne' hu
    simp only [mul_zero, sub_zero, mul_eq_zero, hp, false_or] at h1 h2
    have h3 : 0 ≤ (1 - l) * (startWidth ε * (1 - ε * startShear ε) /
        (π * ((startWidth ε * cn t) ^ 2 + ε ^ 2))) :=
      mul_nonneg (by linarith) (div_nonneg (mul_nonneg ha.le (by nlinarith [hε.1]))
        (mul_pos pi_pos hd).le)
    have h4 : 0 < (1 - l) * (startWidth ε * (1 - ε * startShear ε) /
        (π * ((startWidth ε * cn t) ^ 2 + ε ^ 2))) + l := by
      rcases hl0.eq_or_lt with rfl | h
      · have : 0 < 1 - ε * startShear ε := by nlinarith [hε.1]
        simp only [sub_zero, one_mul, add_zero]
        positivity
      · linarith
    have e : -cn t * ((1 - l) * (startWidth ε * (1 - ε * startShear ε) /
        (π * ((startWidth ε * cn t) ^ 2 + ε ^ 2))) + l) = 0 := by
      rw [← h2]
      ring
    have hC0 : cn t = 0 := neg_eq_zero.1 ((mul_eq_zero.1 e).resolve_right h4.ne')
    rw [hC0] at h1
    simp only [mul_zero, zero_pow two_ne_zero, zero_add] at h1
    rcases hl0.eq_or_lt with rfl | h
    · simp [hε.1.ne'] at h1
    · have : 0 ≤ (1 - l) * (ε / ε ^ 2) :=
        mul_nonneg (by linarith) (div_nonneg hε.1.le (sq_nonneg ε))
      linarith

/-- The first stages: from the loop at height `ε` to linear heights. -/
theorem isStage_first (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    IsStage (firstCurve ε l) (firstFraming ε l) := by
  obtain ⟨hW, hZ, hF⟩ := contDiff_first hε.1.ne'
  have sl : ContDiff ℝ ∞ fun t : ℝ => (l, t) := contDiff_const.prodMk contDiff_id
  have ha := startWidth_pos hε
  have ha2 := startWidth_sq hε
  have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith [hε.1, hε.2]
  obtain ⟨hl0, hl1⟩ := hl
  refine isStage_stagePt (by norm_num)
    (fun x => (1 - l) * (1 / 2 + arctan (startWidth ε * x / ε) / π) + l * (1 / 2 + x / 4))
    ?_ (fun t => rfl) (hW.comp sl) (hZ.comp sl) ?_ (hF.comp sl) ?_ ?_ ?_ ?_
  · intro x y hxy
    have h1 : arctan (startWidth ε * x / ε) < arctan (startWidth ε * y / ε) :=
      arctan_strictMono ((div_lt_div_iff_of_pos_right hε.1).2 (mul_lt_mul_of_pos_left hxy ha))
    have h2 := (div_lt_div_iff_of_pos_right pi_pos).2 h1
    rcases hl0.eq_or_lt with h | h
    · subst h; simpa using h2
    · simp only
      nlinarith
  · intro t; simp [firstW, squareShift, cn_add_one]
  · intro t; simp [firstFraming, cn_add_one]
  · intro t
    have h1 := neg_pi_div_two_lt_arctan (startWidth ε * cn t / ε)
    have h2 := arctan_lt_pi_div_two (startWidth ε * cn t / ε)
    have h3 : arctan (startWidth ε * cn t / ε) / π ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
      ⟨(lt_div_iff₀ pi_pos).2 (by linarith), (div_lt_iff₀ pi_pos).2 (by linarith)⟩
    obtain ⟨h4, h5⟩ := linearHeight_mem t
    simp only [firstHeight]
    rcases hl0.eq_or_lt with rfl | h
    · constructor <;> linarith [h3.1, h3.2]
    · constructor <;>
        nlinarith [h3.1, h3.2, mul_pos h h4, mul_pos h (sub_pos.2 h5),
          mul_nonneg (sub_nonneg.2 hl1) (show (0 : ℝ) ≤ 1 / 2 +
            arctan (startWidth ε * cn t / ε) / π by linarith [h3.1]),
          mul_nonneg (sub_nonneg.2 hl1) (show (0 : ℝ) ≤ 1 / 2 -
            arctan (startWidth ε * cn t / ε) / π by linarith [h3.2])]
  · intro t hu h0
    have hC := sn_sq_add_cn_sq t
    set C := cn t
    set S := sn t
    have hn : (startWidth ε * C) ^ 2 = 25 / 16 * (1 - ε ^ 2) * C ^ 2 := by rw [mul_pow, ha2]
    have hlo : 16 / 25 * (1 - 1 / 10) ≤ C ^ 2 := by
      by_contra h
      push Not at h
      have e1 : log ((startWidth ε * C) ^ 2 + ε ^ 2) < 0 :=
        log_neg (denom_pos hε.1.ne' _) (by rw [hn]; nlinarith)
      have e2 : squareShift t < 0 := by simp only [squareShift]; linarith
      simp only [firstW] at h0
      rcases hl0.eq_or_lt with rfl | h'
      · linarith
      · nlinarith [mul_neg_of_pos_of_neg h' e2,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hl1) e1.le]
    have hhi : C ^ 2 ≤ 16 / 25 := by
      by_contra h
      push Not at h
      have e1 : 0 < log ((startWidth ε * C) ^ 2 + ε ^ 2) :=
        log_pos (by rw [hn]; nlinarith)
      have e2 : 0 < squareShift t := by simp only [squareShift]; linarith
      simp only [firstW] at h0
      rcases hl0.eq_or_lt with rfl | h'
      · linarith
      · nlinarith [mul_pos h' e2, mul_nonneg (sub_nonneg.2 hl1) e1.le]
    rcases sq_eq_one_iff.1 hu with e | e <;> nlinarith
  · intro t
    have hC := sn_sq_add_cn_sq t
    have hw : HasDerivAt (firstW ε l) ((1 - l) * (1 / 2 * (2 * (startWidth ε * cn t) *
        (startWidth ε * -(2 * π * sn t)) / ((startWidth ε * cn t) ^ 2 + ε ^ 2))) +
        l * -(25 / 4 * π * (sn t * cn t))) t :=
      ((((((hasDerivAt_cn t).const_mul (startWidth ε)).pow 2).add_const (ε ^ 2)).log
        (denom_pos hε.1.ne' _).ne').const_mul (1 / 2)).const_mul (1 - l) |>.add
          ((hasDerivAt_squareShift t).const_mul l) |>.congr_deriv (by norm_num)
    have hz : HasDerivAt (firstHeight ε l) ((1 - l) * ((1 / (1 + (startWidth ε * cn t / ε) ^ 2) *
        (startWidth ε * -(2 * π * sn t) / ε)) / π) + l * (-(π * sn t) / 2)) t :=
      (((((hasDerivAt_cn t).const_mul (startWidth ε)).div_const ε).arctan.div_const π).const_add
        (1 / 2)).const_mul (1 - l) |>.add ((hasDerivAt_linearHeight t).const_mul l)
    rw [(hasDerivAt_stagePt _ _ hw hz).deriv]
    exact independent_first hε ⟨hl0, hl1⟩ ha hC

/-- The widening stages. -/
theorem isStage_widen {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    IsStage (stagePt (5 / 4) (1 / 2 + 5 / 2 * l) squareShift linearHeight) levelFraming := by
  obtain ⟨hl0, hl1⟩ := hl
  refine isStage_stagePt (by positivity) _ strictMono_linearHeight (fun _ => rfl)
    ((contDiff_const.mul (contDiff_cn.pow 2)).sub contDiff_const)
    (contDiff_const.add (contDiff_cn.div_const 4)) (fun t => by simp [squareShift, cn_add_one])
    contDiff_levelFraming (fun t => by simp [levelFraming, cn_add_one]) linearHeight_mem ?_ ?_
  · intro t hu h0
    have hC := sn_sq_add_cn_sq t
    simp only [squareShift] at h0
    have hc2 : cn t ^ 2 = (4 / 5) ^ 2 := by linarith
    have hs2 : sn t ^ 2 = (3 / 5) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc2 with e | e <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs2 with e' | e' <;> rw [e, e'] at hu <;> nlinarith
  · intro t
    rw [(hasDerivAt_stagePt _ _ (hasDerivAt_squareShift t) (hasDerivAt_linearHeight t)).deriv]
    refine independent_of_minor ?_
    have hC := sn_sq_add_cn_sq t
    simp only [levelFraming]
    by_cases hu : (1 / 2 + 5 / 2 * l) * cn t - 5 / 4 * sn t = 0
    · refine .inr (.inr ?_)
      have hS : sn t ≠ 0 := fun h => by
        rw [h] at hu hC
        have : cn t ≠ 0 := fun h' => by rw [h'] at hC; norm_num at hC
        simp [this] at hu
        linarith
      have : 0 < π * (25 / 4 * cn t ^ 2 + 1 / 2) := by positivity
      exact ne_of_eq_of_ne (by ring) (mul_ne_zero hS this.ne')
    · exact .inl (by simpa [pi_ne_zero] using hu)

/-- The stages that make the curve a figure eight. -/
theorem isStage_straighten {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    IsStage (stagePt (5 / 4 * (1 - l)) 3
      (fun t => (1 - l) * squareShift t + l * (2 * sn t * cn t)) linearHeight) levelFraming := by
  obtain ⟨hl0, hl1⟩ := hl
  refine isStage_stagePt (by norm_num) _ strictMono_linearHeight (fun _ => rfl)
    ((contDiff_const.mul ((contDiff_const.mul (contDiff_cn.pow 2)).sub contDiff_const)).add
      (contDiff_const.mul ((contDiff_const.mul contDiff_sn).mul contDiff_cn)))
    (contDiff_const.add (contDiff_cn.div_const 4))
    (fun t => by simp [squareShift, cn_add_one, sn_add_one])
    contDiff_levelFraming (fun t => by simp [levelFraming, cn_add_one]) linearHeight_mem ?_ ?_
  · intro t hu h0
    have hC := sn_sq_add_cn_sq t
    simp only [squareShift] at h0
    have hC1 := abs_le.1 (abs_cos_le_one (2 * π * t))
    change -1 ≤ cn t ∧ cn t ≤ 1 at hC1
    wlog hu1 : 5 / 4 * (1 - l) * cn t + 3 * sn t = 1 generalizing t
    · rcases sq_eq_one_iff.1 hu with h | h
      · exact hu1 h
      · refine this (t + 1 / 2) ?_ ?_ ?_ ?_ ?_ <;>
          simp only [cn, sn, mul_add, show (2 : ℝ) * π * (1 / 2) = π by ring, cos_add_pi,
            sin_add_pi] at * <;> first | linarith | nlinarith | (constructor <;> linarith)
    set C := cn t
    set S := sn t
    clear hu
    rcases le_total 0 C with hC0 | hC0
    · rcases le_total 0 S with hS | hS
      · have hS1 : S ≤ 1 / 3 := by nlinarith
        have hC2 : 8 / 9 ≤ C ^ 2 := by nlinarith
        have : 0 < C := by nlinarith
        rcases hl0.eq_or_lt with rfl | h
        · nlinarith
        · rcases hS.eq_or_lt with h' | h'
          · rw [← h'] at h0 hu1
            nlinarith
          · nlinarith [mul_pos h (mul_pos h' this)]
      · have hl2 : l ≤ 1 / 5 := by nlinarith
        have hS1 : -(1 / 12) ≤ S := by nlinarith
        have hC2 : 143 / 144 ≤ C ^ 2 := by nlinarith
        nlinarith [mul_nonneg hl0 (mul_nonneg hC0 (neg_nonneg.2 hS))]
    · have hS : (1 : ℝ) / 3 ≤ S := by nlinarith
      rcases hC0.eq_or_lt with h | h
      · rw [h] at hu1 hC
        nlinarith
      · rcases hl0.eq_or_lt with rfl | hl'
        · nlinarith
        · have h2SC : l * (2 * S * C) < 0 :=
            mul_neg_of_pos_of_neg hl' (mul_neg_of_pos_of_neg (by linarith) h)
          have hpos : 0 < 25 / 16 * C ^ 2 - 1 := by nlinarith
          nlinarith [mul_nonneg hl0 (sub_nonneg.2 hl1), mul_pos hpos hl']
  · intro t
    have hw : HasDerivAt (fun t => (1 - l) * squareShift t + l * (2 * sn t * cn t))
        ((1 - l) * -(25 / 4 * π * (sn t * cn t)) +
          l * (4 * π * (cn t ^ 2 - sn t ^ 2))) t :=
      ((hasDerivAt_squareShift t).const_mul (1 - l)).add
        ((((hasDerivAt_sn t).const_mul 2).mul (hasDerivAt_cn t)).const_mul l |>.congr_deriv
          (by ring))
    rw [(hasDerivAt_stagePt _ _ hw (hasDerivAt_linearHeight t)).deriv]
    refine independent_of_minor ?_
    have hC := sn_sq_add_cn_sq t
    simp only [levelFraming]
    by_cases hu : 3 * cn t - 5 / 4 * (1 - l) * sn t = 0
    · refine .inr (.inr ?_)
      set C := cn t
      set S := sn t
      have hS : S ≠ 0 := fun h => by
        rw [h] at hu hC
        nlinarith
      have eC : C = 5 / 12 * (1 - l) * S := by linarith
      have : 0 < π * S ^ 2 * ((25 / 4) * (1 - l) * (5 / 12 * (1 - l)) ^ 2 +
          4 * l * (5 / 12 * (1 - l)) * (1 - (5 / 12 * (1 - l)) ^ 2)) + π / 2 := by
        have : 0 ≤ 1 - (5 / 12 * (1 - l)) ^ 2 := by nlinarith
        have : 0 ≤ 1 - l := by linarith
        positivity
      exact ne_of_eq_of_ne (by rw [eC]; ring) (mul_ne_zero hS this.ne')
    · exact .inl (by simpa [pi_ne_zero] using hu)

/-- The figure eight in stretched coordinates. -/
def eightStage : ℝ → Pt := stagePt 0 3 (fun t => 2 * sn t * cn t) linearHeight

/-- The framing turning once, at stage `l` from `levelFraming`. -/
def turnFraming (l t : ℝ) : Pt :=
  ((l * (sn t * (2 * (cn t ^ 2 - sn t ^ 2))), 1 - l - l * (3 * (sn t * cn t))), -cn t)

lemma contDiff_turnFraming : ContDiff ℝ ∞ fun q : ℝ × ℝ => turnFraming q.1 q.2 := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => cn q.2 := contDiff_cn.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => sn q.2 := contDiff_sn.comp contDiff_snd
  exact ((contDiff_fst.mul (hs.mul (contDiff_const.mul ((hc.pow 2).sub (hs.pow 2))))).prodMk
    ((contDiff_const.sub contDiff_fst).sub
      (contDiff_fst.mul (contDiff_const.mul (hs.mul hc))))).prodMk hc.neg

lemma hasDerivAt_eightStage (t : ℝ) : HasDerivAt eightStage
    ((6 * π * cn t, 4 * π * (cn t ^ 2 - sn t ^ 2)), -(π * sn t) / 2) t := by
  refine (hasDerivAt_stagePt 0 3 (((hasDerivAt_sn t).const_mul 2).mul (hasDerivAt_cn t))
    (hasDerivAt_linearHeight t)).congr_deriv ?_
  simp only [Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, trivial⟩ <;> ring

lemma eightStage_off (t : ℝ) (hu : (0 * cn t + 3 * sn t) ^ 2 = 1) : 2 * sn t * cn t ≠ 0 := by
  have hC := sn_sq_add_cn_sq t
  simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, not_or]
  exact ⟨fun h => by rw [h] at hu; norm_num at hu, fun h => by rw [h] at hC; nlinarith⟩

/-- The stages that turn the framing of the figure eight. -/
theorem isStage_turn {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : IsStage eightStage (turnFraming l) := by
  refine isStage_stagePt (by norm_num) _ strictMono_linearHeight (fun _ => rfl)
    ((contDiff_const.mul contDiff_sn).mul contDiff_cn)
    (contDiff_const.add (contDiff_cn.div_const 4)) (fun t => by simp [cn_add_one, sn_add_one])
    (contDiff_turnFraming.comp (contDiff_const.prodMk contDiff_id))
    (fun t => by simp [turnFraming, cn_add_one, sn_add_one]) linearHeight_mem eightStage_off ?_
  intro t
  show LinearIndependent ℝ ![deriv eightStage t, _]
  rw [(hasDerivAt_eightStage t).deriv]
  refine independent_of_minor ?_
  have hC := sn_sq_add_cn_sq t
  simp only [turnFraming]
  set C := cn t
  set S := sn t
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  rcases eq_or_ne C 0 with h | h
  · simp [h, pi_ne_zero] at h1 h2 h3
    have hS : S ^ 2 = 1 := by rw [h] at hC; linarith
    rcases hl.1.eq_or_lt with rfl | h'
    · simp at h3
      rw [h3] at hS
      norm_num at hS
    · have : l * (S * (2 * -S ^ 2)) ≠ 0 := by
        refine mul_ne_zero h'.ne' (mul_ne_zero ?_ ?_) <;> intro e <;> nlinarith
      simp_all
  · have e : -(6 * π * C ^ 2) + π * S / 2 * (l * (S * (2 * (C ^ 2 - S ^ 2)))) = 0 := by
      linarith [show -(6 * π * C ^ 2) + π * S / 2 * (l * (S * (2 * (C ^ 2 - S ^ 2)))) =
        6 * π * C * -C - -(π * S) / 2 * (l * (S * (2 * (C ^ 2 - S ^ 2)))) by ring]
    have : 0 < C ^ 2 := by positivity
    have h4 : l * (S ^ 2 * (C ^ 2 - S ^ 2)) ≤ C ^ 2 := by
      have h5 : 0 ≤ l * S ^ 2 := mul_nonneg hl.1 (sq_nonneg S)
      have h6 : l * S ^ 2 ≤ 1 := mul_le_one₀ hl.2 (sq_nonneg S) (by linarith [sq_nonneg C])
      rcases le_total (C ^ 2 - S ^ 2) 0 with h' | h'
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos h5 h']
      · nlinarith [mul_le_mul_of_nonneg_right h6 h', sq_nonneg S]
    nlinarith [pi_pos]

end Canon.Skein.TwicePuncturedDisc.DiagonalLoop

end
