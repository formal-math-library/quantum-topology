import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Profiles
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Shapes

/-!
# The curves of the height exchange

Two chords with adjacent heights on the left, the same pair drawn with one crossing near
`x = 1/4`, the two smoothings of that crossing, and the caps, turnbacks and ovals into which the
smoothings deform. Each is shown to have its shape.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.Bigon

open Real (smoothTransition)

variable {bl bt : ℝ}

/-- The scale of the position along the strip near the crossing. -/
def crossScale : ℝ := 1 / (4 * flatTop)

lemma crossScale_pos : 0 < crossScale := by
  have := one_le_flatTop
  rw [crossScale]; positivity

lemma crossScale_mul_flatTop : crossScale * flatTop = 1 / 4 := by
  have := one_le_flatTop
  rw [crossScale]; field_simp

lemma crossScale_le : crossScale ≤ 1 / 4 := by
  have := one_le_flatTop
  rw [crossScale]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The position along the strip as a function of the parameter near the crossing. -/
def crossY (u : ℝ) : ℝ := crossScale * flatRamp u

lemma contDiff_crossY : ContDiff ℝ ∞ crossY := contDiff_const.mul contDiff_flatRamp

lemma abs_crossY_le (u : ℝ) : |crossY u| ≤ 1 / 4 := by
  rw [crossY, abs_mul, abs_of_pos crossScale_pos, ← crossScale_mul_flatTop]
  exact mul_le_mul_of_nonneg_left (abs_flatRamp_le u) crossScale_pos.le

lemma crossY_of_two_le {u : ℝ} (h : 2 ≤ u) : crossY u = 1 / 4 := by
  rw [crossY, flatRamp_of_two_le h, crossScale_mul_flatTop]

lemma crossY_neg (u : ℝ) : crossY (-u) = -crossY u := by simp [crossY, flatRamp_neg]

lemma crossY_of_le_neg_two {u : ℝ} (h : u ≤ -2) : crossY u = -(1 / 4) := by
  rw [← neg_neg u, crossY_neg, crossY_of_two_le (by linarith)]

lemma crossY_of_abs_le {u : ℝ} (h : |u| ≤ 1) : crossY u = crossScale * u := by
  rw [crossY, flatRamp_of_abs_le h]

/-- The parameter near the crossing as a function of the position across the strip. -/
def crossParam (x : ℝ) : ℝ := 256 * (x - 1 / 4)

/-- Left of the crossing the heights move apart to their values on the edge. -/
def leftShift (x : ℝ) : ℝ := smoothTransition (-crossParam x - 2)

/-- The height on the right edge, linear in the position. -/
def rightHeight (bl bt y : ℝ) : ℝ := (bl + bt) / 2 + 2 * (bt - bl) * y

/-- The height of the pair near the crossing. -/
def pairHeight (bl bt x y : ℝ) : ℝ :=
  1 / 2 - leftShift x * y / 4 + lateRamp x * (rightHeight bl bt y - (1 / 2 - leftShift x * y / 4))

/-- The height that falls with the position up to `x = 3/4`. -/
def slantHeight (bl bt x y : ℝ) : ℝ :=
  1 / 2 - y / 4 + lateRamp x * (rightHeight bl bt y - (1 / 2 - y / 4))

lemma contDiff_leftShift : ContDiff ℝ ∞ leftShift :=
  smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).neg.sub
    contDiff_const)

lemma contDiff_pairHeight {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun t => pairHeight bl bt (f t) (g t) := by
  have h0 := ((contDiff_const (c := (1 / 2 : ℝ))).sub
    (((contDiff_leftShift.comp hf).mul hg).div_const 4))
  exact h0.add ((isProfile_lateRamp.smooth.comp hf).mul
    ((contDiff_const.add (contDiff_const.mul hg)).sub h0))

lemma contDiff_slantHeight {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun t => slantHeight bl bt (f t) (g t) := by
  have h0 := ((contDiff_const (c := (1 / 2 : ℝ))).sub (hg.div_const 4))
  exact h0.add ((isProfile_lateRamp.smooth.comp hf).mul
    ((contDiff_const.add (contDiff_const.mul hg)).sub h0))

lemma leftShift_mem (x : ℝ) : leftShift x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma leftShift_eq_zero {x : ℝ} (h : -2 ≤ crossParam x) : leftShift x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma leftShift_zero : leftShift 0 = 1 := smoothTransition.one_of_one_le (by norm_num [crossParam])

lemma leftBase_mem {s y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ 1 / 4) :
    1 / 2 - s * y / 4 ∈ Icc (7 / 16 : ℝ) (9 / 16) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  constructor <;> nlinarith [hs.1, hs.2]

lemma rightHeight_mem (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) {y : ℝ}
    (hy : |y| ≤ 1 / 4) : rightHeight bl bt y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  have := convex_mem_Ioo hl ht (show 1 / 2 + 2 * y ∈ Icc (0 : ℝ) 1 by
    constructor <;> linarith)
  convert this using 1
  rw [rightHeight]; ring

lemma rightHeight_bot : rightHeight bl bt (-(1 / 4)) = bl := by rw [rightHeight]; ring

lemma rightHeight_top : rightHeight bl bt (1 / 4) = bt := by rw [rightHeight]; ring

section Height

variable {x y : ℝ}

lemma pairHeight_window (hx : x ≤ 3 / 4) (hy : |y| ≤ 1 / 4) :
    pairHeight bl bt x y ∈ Icc (7 / 16 : ℝ) (9 / 16) := by
  rw [pairHeight, lateRamp_of_le hx, zero_mul, add_zero]
  exact leftBase_mem (leftShift_mem x) hy

lemma slantHeight_window (hx : x ≤ 3 / 4) (hy : |y| ≤ 1 / 4) :
    slantHeight bl bt x y ∈ Icc (7 / 16 : ℝ) (9 / 16) := by
  rw [slantHeight, lateRamp_of_le hx, zero_mul, add_zero]
  simpa using leftBase_mem (s := 1) ⟨zero_le_one, le_rfl⟩ hy

lemma pairHeight_mem (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hy : |y| ≤ 1 / 4) :
    pairHeight bl bt x y ∈ Ioo (0 : ℝ) 1 := by
  have h := leftBase_mem (leftShift_mem x) hy
  exact convex_mem_Ioo ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans_lt (by norm_num)⟩
    (rightHeight_mem hl ht hy) ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma slantHeight_mem (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hy : |y| ≤ 1 / 4) :
    slantHeight bl bt x y ∈ Ioo (0 : ℝ) 1 := by
  have h := leftBase_mem (s := 1) ⟨zero_le_one, le_rfl⟩ hy
  rw [one_mul] at h
  exact convex_mem_Ioo ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans_lt (by norm_num)⟩
    (rightHeight_mem hl ht hy) ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma pairHeight_zero : pairHeight bl bt 0 y = 1 / 2 - y / 4 := by
  rw [pairHeight, leftShift_zero, isProfile_lateRamp.zero]; ring

lemma pairHeight_one : pairHeight bl bt 1 y = rightHeight bl bt y := by
  rw [pairHeight, isProfile_lateRamp.one]; ring

lemma slantHeight_one : slantHeight bl bt 1 y = rightHeight bl bt y := by
  rw [slantHeight, isProfile_lateRamp.one]; ring

end Height

lemma contDiff_bend_sq : ContDiff ℝ ∞ fun w : ℝ => bend (w ^ 2) :=
  contDiff_bend.comp (contDiff_id.pow 2)

lemma bend_sq_eq_zero {w : ℝ} (h : 1 / 2 ≤ |w|) : bend (w ^ 2) = 0 :=
  bend_eq_zero (by nlinarith [sq_abs w])

/-! ### Two chords, the crossing, and the smoothing that keeps two chords -/

/-- A chord of the pair: position `y`, height `a` on the left and `b` on the right. -/
def pairChordHeight (a b t : ℝ) : ℝ := a + lateRamp t * (b - a)

lemma isGraphPair_chords (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) {a a' : ℝ}
    (ha : a ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (ha' : a' ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (hne : a ≠ a') :
    IsGraphPair bl bt ![fun _ => -(1 / 4), fun _ => 1 / 4]
      ![pairChordHeight a bl, pairChordHeight a' bt] where
  smooth i := by
    fin_cases i <;> exact ⟨contDiff_const,
      contDiff_const.add (isProfile_lateRamp.smooth.mul contDiff_const)⟩
  window i t h := by
    fin_cases i <;> simp [pairChordHeight, lateRamp_of_le h.2] <;>
      constructor <;> linarith [ha.1, ha.2, ha'.1, ha'.2]
  position _ _ := ⟨rfl, rfl⟩
  height i t h := by
    have hI : ∀ {z : ℝ}, z ∈ Ioo (1 / 4 : ℝ) (3 / 4) → z ∈ Ioo (0 : ℝ) 1 := fun h =>
      ⟨by linarith [h.1], by linarith [h.2]⟩
    fin_cases i
    exacts [convex_mem_Ioo (hI ha) hl (isProfile_lateRamp.mem t h),
      convex_mem_Ioo (hI ha') ht (isProfile_lateRamp.mem t h)]
  start := by simpa [pairChordHeight, isProfile_lateRamp.zero] using hne
  finish := by simp [pairChordHeight, isProfile_lateRamp.one]
  apart _ _ := .inl (by norm_num)

/-- The positions of the strands at the crossing, the lower-indexed one passing below. -/
def crossingPosition : Fin 2 → ℝ → ℝ :=
  ![fun t => -crossY (crossParam t), fun t => crossY (crossParam t)]

/-- The heights of the strands at the crossing. -/
def crossingHeight (bl bt : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun t => pairHeight bl bt t (-crossY (crossParam t)),
    fun t => pairHeight bl bt t (crossY (crossParam t)) + bend (crossParam t ^ 2) / 4]

lemma contDiff_crossParam : ContDiff ℝ ∞ crossParam :=
  contDiff_const.mul (contDiff_id.sub contDiff_const)

lemma crossParam_gt {t : ℝ} (h : 3 / 4 < t) : 128 < crossParam t := by rw [crossParam]; linarith

lemma bend_crossParam {t : ℝ} (h : 3 / 4 < t) : bend (crossParam t ^ 2) = 0 :=
  bend_sq_eq_zero (by
    have := crossParam_gt h
    linarith [le_abs_self (crossParam t)])

lemma crossingHeight_zero_lt_one {t : ℝ} (ht : t ≤ 3 / 4) :
    crossingHeight bl bt 0 t ≤ crossingHeight bl bt 1 t := by
  show pairHeight bl bt t _ ≤ pairHeight bl bt t _ + _
  simp only [pairHeight, lateRamp_of_le ht, zero_mul, add_zero]
  rcases le_or_gt (-2) (crossParam t) with h | h
  · rw [leftShift_eq_zero h]
    linarith [bend_nonneg (crossParam t ^ 2)]
  · rw [crossY_of_le_neg_two h.le]
    nlinarith [bend_nonneg (crossParam t ^ 2), (leftShift_mem t).1]

lemma isGraphPair_crossing (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) :
    IsGraphPair bl bt crossingPosition (crossingHeight bl bt) := by
  have hc := contDiff_crossY.comp contDiff_crossParam
  have hy : ∀ t, |-crossY (crossParam t)| ≤ 1 / 4 := fun t => by
    rw [abs_neg]; exact abs_crossY_le _
  have hwin : ∀ t ∈ Icc (0 : ℝ) (3 / 4), ∀ i,
      crossingHeight bl bt i t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun t h i => by
    have h0 := pairHeight_window (bl := bl) (bt := bt) h.2 (hy t)
    have h1 := pairHeight_window (bl := bl) (bt := bt) h.2 (abs_crossY_le (crossParam t))
    have := bend_nonneg (crossParam t ^ 2)
    have := bend_le (crossParam t ^ 2)
    fin_cases i <;> simp [crossingHeight] <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  refine ⟨fun i => ?_, fun i t h => hwin t h i, fun t h => ?_, fun i t h => ?_, ?_, ⟨?_, ?_⟩,
    fun t h => ?_⟩
  · fin_cases i
    exacts [⟨hc.neg, contDiff_pairHeight contDiff_id hc.neg⟩,
      ⟨hc, (contDiff_pairHeight contDiff_id hc).add
        ((contDiff_bend_sq.comp contDiff_crossParam).div_const 4)⟩]
  · have := crossParam_gt h.1
    simp [crossingPosition, crossY_of_two_le (show 2 ≤ crossParam t by linarith)]
  · rcases le_or_gt t (3 / 4) with h' | h'
    · exact ⟨lt_trans (by norm_num) (hwin t ⟨h.1, h'⟩ i).1,
        lt_trans (hwin t ⟨h.1, h'⟩ i).2 (by norm_num)⟩
    · fin_cases i
      · exact pairHeight_mem hl ht (hy t)
      · show pairHeight bl bt t _ + _ ∈ _
        rw [bend_crossParam h', zero_div, add_zero]
        exact pairHeight_mem hl ht (abs_crossY_le _)
  · have e : crossY (crossParam 0) = -(1 / 4) := crossY_of_le_neg_two (by norm_num [crossParam])
    have b : bend (crossParam 0 ^ 2) = 0 := bend_sq_eq_zero (by norm_num [crossParam])
    norm_num [crossingHeight, pairHeight_zero, e, b]
  · show pairHeight bl bt 1 (-crossY (crossParam 1)) = bl
    rw [pairHeight_one, crossY_of_two_le (by norm_num [crossParam]), rightHeight_bot]
  · show pairHeight bl bt 1 (crossY (crossParam 1)) + _ = bt
    rw [pairHeight_one, crossY_of_two_le (by norm_num [crossParam]), rightHeight_top,
      bend_crossParam (by norm_num), zero_div, add_zero]
  · rcases eq_or_ne (crossY (crossParam t)) 0 with e | e
    · refine .inr (ne_of_lt ?_)
      have hu : crossParam t = 0 :=
        flatRamp_eq_zero ((mul_eq_zero.1 e).resolve_left crossScale_pos.ne')
      show pairHeight bl bt t _ < pairHeight bl bt t _ + _
      rw [e, neg_zero, hu]
      exact lt_add_of_pos_right _ (div_pos (bend_pos (by norm_num)) (by norm_num))
    · refine .inl fun h' => e ?_
      have : -crossY (crossParam t) = crossY (crossParam t) := h'
      linarith

/-- The upper position in the smoothing that keeps two chords. -/
def splitTop (t : ℝ) : ℝ :=
  crossScale * √(flatRamp (crossParam t) ^ 2 + 4 * bend (crossParam t ^ 2))

/-- The positions in the smoothing that keeps two chords. -/
def splitPosition : Fin 2 → ℝ → ℝ := ![fun t => -splitTop t, splitTop]

/-- The heights in the smoothing that keeps two chords. -/
def splitHeight (bl bt : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun t => pairHeight bl bt t (-splitTop t), fun t => pairHeight bl bt t (splitTop t)]

lemma split_radicand_pos (t : ℝ) :
    0 < flatRamp (crossParam t) ^ 2 + 4 * bend (crossParam t ^ 2) := by
  rcases eq_or_ne (flatRamp (crossParam t)) 0 with e | e
  · rw [flatRamp_eq_zero e]
    have := bend_pos (show (0 : ℝ) ^ 2 < 1 / 4 by norm_num)
    positivity
  · have := bend_nonneg (crossParam t ^ 2)
    positivity

lemma splitTop_pos (t : ℝ) : 0 < splitTop t :=
  mul_pos crossScale_pos (Real.sqrt_pos.2 (split_radicand_pos t))

lemma splitTop_eq {t : ℝ} (h : 1 / 2 ≤ |crossParam t|) :
    splitTop t = |crossY (crossParam t)| := by
  rw [splitTop, bend_sq_eq_zero h, mul_zero, add_zero, Real.sqrt_sq_eq_abs, crossY, abs_mul,
    abs_of_pos crossScale_pos]

lemma splitTop_le (t : ℝ) : splitTop t ≤ 1 / 4 := by
  rcases le_or_gt (1 / 2) |crossParam t| with h | h
  · rw [splitTop_eq h]; exact abs_crossY_le _
  · have h' := abs_lt.1 h
    have hs : √(flatRamp (crossParam t) ^ 2 + 4 * bend (crossParam t ^ 2)) ≤ 1 := by
      rw [flatRamp_of_abs_le (by linarith)]
      exact Real.sqrt_le_one.2 (by nlinarith [bend_le (crossParam t ^ 2)])
    calc splitTop t ≤ crossScale * 1 := mul_le_mul_of_nonneg_left hs crossScale_pos.le
      _ ≤ 1 / 4 := by rw [mul_one]; exact crossScale_le

lemma isGraphPair_split (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) :
    IsGraphPair bl bt splitPosition (splitHeight bl bt) := by
  have hc : ContDiff ℝ ∞ splitTop := contDiff_const.mul (ContDiff.sqrt
    (((contDiff_flatRamp.comp contDiff_crossParam).pow 2).add
      (contDiff_const.mul (contDiff_bend_sq.comp contDiff_crossParam)))
    fun t => (split_radicand_pos t).ne')
  have habs : ∀ t, |splitTop t| ≤ 1 / 4 ∧ |-splitTop t| ≤ 1 / 4 := fun t => by
    rw [abs_neg, abs_of_pos (splitTop_pos t)]; exact ⟨splitTop_le t, splitTop_le t⟩
  have one : ∀ t, 3 / 4 < t → splitTop t = 1 / 4 := fun t h => by
    have := crossParam_gt h
    rw [splitTop_eq (by linarith [le_abs_self (crossParam t)]), crossY_of_two_le (by linarith)]
    norm_num
  have zero : splitTop 0 = 1 / 4 := by
    rw [splitTop_eq (by norm_num [crossParam]), crossY_of_le_neg_two (by norm_num [crossParam])]
    norm_num
  refine ⟨fun i => ?_, fun i t h => ?_, fun t h => ?_, fun i t _ => ?_, ?_, ⟨?_, ?_⟩,
    fun t _ => .inl (ne_of_lt (show -splitTop t < splitTop t by linarith [splitTop_pos t]))⟩
  · fin_cases i
    exacts [⟨hc.neg, contDiff_pairHeight contDiff_id hc.neg⟩,
      ⟨hc, contDiff_pairHeight contDiff_id hc⟩]
  · fin_cases i
    exacts [Icc_subset_Ioo (by norm_num) (by norm_num) (pairHeight_window h.2 (habs t).2),
      Icc_subset_Ioo (by norm_num) (by norm_num) (pairHeight_window h.2 (habs t).1)]
  · simp [splitPosition, one t h.1]
  · fin_cases i
    exacts [pairHeight_mem hl ht (habs t).2, pairHeight_mem hl ht (habs t).1]
  · norm_num [splitHeight, pairHeight_zero, zero]
  · show pairHeight bl bt 1 (-splitTop 1) = bl
    rw [pairHeight_one, one 1 (by norm_num), rightHeight_bot]
  · show pairHeight bl bt 1 (splitTop 1) = bt
    rw [pairHeight_one, one 1 (by norm_num), rightHeight_top]

/-! ### Caps and turnbacks -/

lemma smoothingWidth_le (w : ℝ) : smoothingWidth w ≤ |w| + 1 / 2 := by
  rw [smoothingWidth, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [bend_le (w ^ 2), sq_abs w, abs_nonneg w]⟩

lemma mul_deriv_smoothingWidth_pos {w : ℝ} (h : 1 / 2 < |w|) : 0 < w * deriv smoothingWidth w := by
  have hev : smoothingWidth =ᶠ[𝓝 w] fun v => |v| := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with v hv
    exact smoothingWidth_eq_abs (bend_sq_eq_zero (le_of_lt hv))
  rw [hev.deriv_eq]
  rcases lt_or_gt_of_ne (show w ≠ 0 by rintro rfl; norm_num at h) with h' | h'
  · have he : (fun v : ℝ => |v|) =ᶠ[𝓝 w] fun v => -v := by
      filter_upwards [eventually_lt_nhds h'] with v hv
      exact abs_of_neg hv
    rw [he.deriv_eq, deriv_neg]
    linarith
  · have he : (fun v : ℝ => |v|) =ᶠ[𝓝 w] fun v => v := by
      filter_upwards [eventually_gt_nhds h'] with v hv
      exact abs_of_pos hv
    rw [he.deriv_eq, deriv_id'']
    linarith

lemma deriv_comp_scale {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k s : ℝ) :
    deriv (fun s => f (k * s)) s = k * deriv f (k * s) :=
  (((hf.differentiable (by simp) (k * s)).hasDerivAt.comp_of_eq s
    ((hasDerivAt_id' s).const_mul k) rfl).congr_deriv (by ring)).deriv

lemma deriv_crossY (u : ℝ) : deriv crossY u = crossScale * flatWeight u :=
  ((hasDerivAt_flatRamp u).const_mul crossScale).deriv

lemma deriv_crossY_nonneg (u : ℝ) : 0 ≤ deriv crossY u := by
  rw [deriv_crossY]; exact mul_nonneg crossScale_pos.le (smoothTransition.nonneg _)

lemma deriv_crossY_pos {u : ℝ} (h : |u| ≤ 1) : 0 < deriv crossY u := by
  rw [deriv_crossY]
  exact mul_pos crossScale_pos (smoothTransition.pos_of_pos (by nlinarith [sq_abs u, abs_nonneg u]))

/-- Across the strip in the cap of the smoothing that turns back. -/
def capX (s : ℝ) : ℝ := 1 / 4 - smoothingWidth (64 * s) / 256

/-- Along the strip in the cap of the smoothing that turns back. -/
def capY (s : ℝ) : ℝ := crossY (64 * s)

/-- Across the strip in the turnback of the smoothing that turns back. -/
def turnedX (s : ℝ) : ℝ := 1 / 4 + smoothingWidth (192 * s) / 256

/-- Along the strip in the turnback of the smoothing that turns back. -/
def turnedY (s : ℝ) : ℝ := crossY (192 * s)

lemma abs_mul_le_of_mem {k s : ℝ} (hk : 0 ≤ k) (hs : s ∈ Icc (-1 : ℝ) 1) : |k * s| ≤ k := by
  rw [abs_mul, abs_of_nonneg hk]
  exact mul_le_of_le_one_right hk (abs_le.2 hs)

lemma isCap_smoothing : IsCap capX capY fun s => pairHeight bl bt (capX s) (capY s) := by
  have hX : ContDiff ℝ ∞ capX :=
    contDiff_const.sub
      ((contDiff_smoothingWidth.comp (contDiff_const.mul contDiff_id)).div_const 256)
  have hY : ContDiff ℝ ∞ capY := contDiff_crossY.comp (contDiff_const.mul contDiff_id)
  have he : ∀ w : ℝ, |w| = 64 → smoothingWidth w = 64 := fun w hw => by
    rw [smoothingWidth_eq_abs (bend_sq_eq_zero (by linarith)), hw]
  have lt : ∀ s, capX s < 1 / 4 := fun s => by rw [capX]; linarith [smoothingWidth_pos (64 * s)]
  have hw : ∀ s, pairHeight bl bt (capX s) (capY s) ∈ Icc (7 / 16 : ℝ) (9 / 16) := fun s =>
    pairHeight_window (by linarith [lt s]) (abs_crossY_le _)
  have mem : ∀ s, pairHeight bl bt (capX s) (capY s) ∈ Ioo (0 : ℝ) 1 := fun s =>
    Icc_subset_Ioo (by norm_num) (by norm_num) (hw s)
  refine ⟨⟨⟨hX, hY, contDiff_pairHeight hX hY⟩, ⟨?_, ?_⟩, fun s hs => ⟨?_, by linarith [lt s]⟩,
    fun s _ => mem s, fun s _ => ?_, fun s hs => ?_, fun s _ hs => ?_⟩,
    fun s _ => ⟨lt s, Icc_subset_Ioo (by norm_num) (by norm_num) (hw s)⟩, ?_⟩
  · rw [capX, he _ (by norm_num)]; norm_num
  · rw [capX, he _ (by norm_num)]; norm_num
  · have h64 : |64 * s| < 64 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      linarith [mul_lt_mul_of_pos_left (abs_lt.2 hs) (by norm_num : (0 : ℝ) < 64)]
    rcases le_or_gt (1 / 2) |64 * s| with h | h
    · rw [capX, smoothingWidth_eq_abs (bend_sq_eq_zero h)]; linarith
    · rw [capX]; linarith [smoothingWidth_le (64 * s)]
  · show 0 ≤ deriv (fun s => crossY (64 * s)) s
    rw [deriv_comp_scale contDiff_crossY]
    exact mul_nonneg (by norm_num) (deriv_crossY_nonneg _)
  · show 0 < deriv (fun s => crossY (64 * s)) s
    rw [deriv_comp_scale contDiff_crossY]
    refine mul_pos (by norm_num) (deriv_crossY_pos ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]; linarith
  · have hd : deriv capX s = -(64 * deriv smoothingWidth (64 * s) / 256) := by
      have := (((contDiff_smoothingWidth.differentiable (by simp) (64 * s)).hasDerivAt.comp_of_eq s
        ((hasDerivAt_id' s).const_mul 64) rfl).div_const 256).const_sub (1 / 4)
      exact (this.congr_deriv (by ring)).deriv
    rw [hd]
    have := mul_deriv_smoothingWidth_pos (w := 64 * s) (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]; linarith)
    nlinarith
  · have h1 : capX 1 = 0 := by rw [capX, he _ (by norm_num)]; norm_num
    have h2 : capX (-1) = 0 := by rw [capX, he _ (by norm_num)]; norm_num
    rw [h1, h2, pairHeight_zero, pairHeight_zero, capY, capY, crossY_of_two_le (by norm_num),
      crossY_of_le_neg_two (by norm_num)]
    norm_num

lemma turned_ge (s : ℝ) : 1 / 4 ≤ turnedX s := by
  rw [turnedX]; linarith [smoothingWidth_pos (192 * s)]

lemma isTurn_smoothing (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) :
    IsTurn bl bt turnedX turnedY fun s => pairHeight bl bt (turnedX s) (turnedY s) := by
  have hX : ContDiff ℝ ∞ turnedX :=
    contDiff_const.add
      ((contDiff_smoothingWidth.comp (contDiff_const.mul contDiff_id)).div_const 256)
  have hY : ContDiff ℝ ∞ turnedY := contDiff_crossY.comp (contDiff_const.mul contDiff_id)
  have he : ∀ w : ℝ, |w| = 192 → smoothingWidth w = 192 := fun w hw => by
    rw [smoothingWidth_eq_abs (bend_sq_eq_zero (by linarith)), hw]
  have e1 : turnedX 1 = 1 := by rw [turnedX, he _ (by norm_num)]; norm_num
  have e2 : turnedX (-1) = 1 := by rw [turnedX, he _ (by norm_num)]; norm_num
  refine ⟨⟨⟨hX, hY, contDiff_pairHeight hX hY⟩, ⟨e2, e1⟩,
    fun s hs => ⟨by linarith [turned_ge s], ?_⟩, fun s _ => pairHeight_mem hl ht (abs_crossY_le _),
    fun s _ => ?_, fun s hs => ?_, fun s _ hs => ?_⟩, fun s hs => ?_,
    fun s hs => ⟨crossY_of_two_le (by linarith), crossY_of_le_neg_two (by linarith)⟩, ?_⟩
  · have h192 : |192 * s| < 192 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
      linarith [mul_lt_mul_of_pos_left (abs_lt.2 hs) (by norm_num : (0 : ℝ) < 192)]
    rcases le_or_gt (1 / 2) |192 * s| with h | h
    · rw [turnedX, smoothingWidth_eq_abs (bend_sq_eq_zero h)]; linarith
    · rw [turnedX]; linarith [smoothingWidth_le (192 * s)]
  · show 0 ≤ deriv (fun s => crossY (192 * s)) s
    rw [deriv_comp_scale contDiff_crossY]
    exact mul_nonneg (by norm_num) (deriv_crossY_nonneg _)
  · show 0 < deriv (fun s => crossY (192 * s)) s
    rw [deriv_comp_scale contDiff_crossY]
    refine mul_pos (by norm_num) (deriv_crossY_pos ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 192)]; linarith
  · have hd : deriv turnedX s = 192 * deriv smoothingWidth (192 * s) / 256 := by
      have := (((contDiff_smoothingWidth.differentiable (by simp) (192 * s)).hasDerivAt.comp_of_eq s
        ((hasDerivAt_id' s).const_mul 192) rfl).div_const 256).const_add (1 / 4)
      exact (this.congr_deriv (by ring)).deriv
    rw [hd]
    have := mul_deriv_smoothingWidth_pos (w := 192 * s) (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 192)]; linarith)
    nlinarith
  · have hx : turnedX s ≤ 3 / 4 := by
      have := smoothingWidth_le (192 * s)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 192)] at this
      rw [turnedX]; linarith
    exact ⟨hx, Icc_subset_Ioo (by norm_num) (by norm_num) (pairHeight_window hx (abs_crossY_le _))⟩
  · rw [e1, e2, pairHeight_one, pairHeight_one, turnedY, turnedY,
      crossY_of_two_le (u := 192 * 1) (by norm_num),
      crossY_of_le_neg_two (u := 192 * -1) (by norm_num), rightHeight_bot, rightHeight_top]
    exact ⟨rfl, rfl⟩

/-- Across the strip in the cap whose part near the edge consists of two strands. -/
def strandCapX (s : ℝ) : ℝ := (2 - turnX s) / 256

/-- Along the strip in the cap whose part near the edge consists of two strands. -/
def strandCapY (s : ℝ) : ℝ := turnWidth (2 * s)

lemma turnX_le (s : ℝ) : turnX s ≤ s ^ 2 + 1 := by
  have h0 := smoothTransition.nonneg ((9 / 16 - s ^ 2) * (16 / 5))
  have := turnArc_le_one s
  simp only [turnX, turnBlend]
  nlinarith

lemma turnX_one : turnX 1 = 2 := by rw [turnX_of_ge (by norm_num)]; norm_num

lemma isCap_strands : IsCap strandCapX strandCapY fun s => 1 / 2 - strandCapY s / 4 := by
  have hX : ContDiff ℝ ∞ strandCapX := (contDiff_const.sub contDiff_turnX).div_const 256
  have hY : ContDiff ℝ ∞ strandCapY := contDiff_turnWidth.comp (contDiff_const.mul contDiff_id)
  have hw : ∀ s, 1 / 2 - strandCapY s / 4 ∈ Icc (7 / 16 : ℝ) (9 / 16) := fun s => by
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_turnWidth_le (2 * s))
    simp only [strandCapY, mem_Icc]
    constructor <;> linarith
  refine ⟨⟨⟨hX, hY, contDiff_const.sub (hY.div_const 4)⟩, ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩,
    fun s _ => Icc_subset_Ioo (by norm_num) (by norm_num) (hw s), fun s _ => ?_, fun s hs => ?_,
    fun s _ hs => ?_⟩, fun s _ => ⟨?_, Icc_subset_Ioo (by norm_num) (by norm_num) (hw s)⟩, ?_⟩
  · rw [strandCapX, turnX_neg, turnX_one]; norm_num
  · rw [strandCapX, turnX_one]; norm_num
  · rcases le_total 0 s with h | h
    · have := strictMonoOn_turnX h (mem_Ici.2 zero_le_one) hs.2
      rw [turnX_one] at this
      rw [strandCapX]; linarith
    · have := strictAntiOn_turnX (show (-1 : ℝ) ∈ Iic 0 by norm_num) h hs.1
      rw [turnX_neg, turnX_one] at this
      rw [strandCapX]; linarith
  · rw [strandCapX]; linarith [half_le_turnX s]
  · show 0 ≤ deriv (fun s => turnWidth (2 * s)) s
    rw [deriv_comp_scale contDiff_turnWidth]
    exact mul_nonneg (by norm_num) (deriv_turnWidth_nonneg _)
  · show 0 < deriv (fun s => turnWidth (2 * s)) s
    rw [deriv_comp_scale contDiff_turnWidth]
    refine mul_pos (by norm_num) (deriv_turnWidth_pos ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  · have hd : deriv strandCapX s = -deriv turnX s / 256 :=
      (((contDiff_turnX.differentiable (by simp) s).hasDerivAt.const_sub 2).div_const 256).deriv
    have := mul_deriv_turnX_pos (show s ≠ 0 by rintro rfl; norm_num at hs)
    rw [hd]; nlinarith
  · rw [strandCapX]; linarith [half_le_turnX s]
  · norm_num [strandCapY, turnWidth_of_ge, turnWidth_of_le]

/-- Across the strip in the round cap. -/
def roundCapX (s : ℝ) : ℝ := Real.cos (Real.pi / 2 * s) / 512

/-- Along the strip in the round cap. -/
def roundCapY (s : ℝ) : ℝ := Real.sin (Real.pi / 2 * s) / 4

lemma isCap_round : IsCap roundCapX roundCapY fun s => 1 / 2 - roundCapY s / 4 := by
  have hl : ContDiff ℝ ∞ fun s : ℝ => Real.pi / 2 * s := contDiff_const.mul contDiff_id
  have hX : ContDiff ℝ ∞ roundCapX := (Real.contDiff_cos.comp hl).div_const 512
  have hY : ContDiff ℝ ∞ roundCapY := (Real.contDiff_sin.comp hl).div_const 4
  have hd : ∀ s, deriv roundCapY s = Real.pi / 8 * Real.cos (Real.pi / 2 * s) ∧
      deriv roundCapX s = -(Real.pi / 1024 * Real.sin (Real.pi / 2 * s)) := fun s => by
    have h := (hasDerivAt_id' s).const_mul (Real.pi / 2)
    exact ⟨((((Real.hasDerivAt_sin _).comp s h).div_const 4).congr_deriv (by ring)).deriv,
      ((((Real.hasDerivAt_cos _).comp s h).div_const 512).congr_deriv (by ring)).deriv⟩
  have hp := Real.pi_pos
  have cnn : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ Real.cos (Real.pi / 2 * s) := fun s hs =>
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hw : ∀ s, 1 / 2 - roundCapY s / 4 ∈ Icc (7 / 16 : ℝ) (9 / 16) := fun s => by
    have h1 := Real.neg_one_le_sin (Real.pi / 2 * s)
    have h2 := Real.sin_le_one (Real.pi / 2 * s)
    simp only [roundCapY, mem_Icc]
    constructor <;> linarith
  refine ⟨⟨⟨hX, hY, contDiff_const.sub (hY.div_const 4)⟩, ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩,
    fun s _ => Icc_subset_Ioo (by norm_num) (by norm_num) (hw s), fun s hs => ?_, fun s hs => ?_,
    fun s hs hs' => ?_⟩, fun s _ => ⟨?_, Icc_subset_Ioo (by norm_num) (by norm_num) (hw s)⟩, ?_⟩
  · simp [roundCapX]
  · simp [roundCapX]
  · rw [roundCapX]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
      (by norm_num)
  · rw [roundCapX]; linarith [Real.cos_le_one (Real.pi / 2 * s)]
  · rw [(hd s).1]
    exact mul_nonneg (by positivity) (cnn s hs)
  · rw [(hd s).1]
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    exact mul_pos (by positivity) (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)
  · rw [(hd s).2]
    rcases lt_or_gt_of_ne (show s ≠ 0 by rintro rfl; norm_num at hs') with h | h
    · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := Real.pi / 2 * s) (by nlinarith)
        (by nlinarith [hs.1])
      nlinarith [mul_pos (mul_pos hp (neg_pos.2 h)) (neg_pos.2 this)]
    · have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 2 * s) (by positivity)
        (by nlinarith [hs.2])
      nlinarith [mul_pos (mul_pos hp h) this]
  · rw [roundCapX]; linarith [Real.cos_le_one (Real.pi / 2 * s)]
  · norm_num [roundCapY, Real.sin_neg]

/-- The scale of the parameter of the turnback that starts two strands at the edge. -/
def farScale : ℝ := √255

lemma farScale_bounds : 15 ≤ farScale ∧ farScale ≤ 16 := by
  refine ⟨Real.le_sqrt_of_sq_le (by norm_num), ?_⟩
  rw [farScale, Real.sqrt_le_iff]
  norm_num

/-- Across the strip in the turnback whose part near the edge is the model turnback. -/
def farX (s : ℝ) : ℝ := turnX (farScale * s) / 256

/-- Along the strip in the turnback whose part near the edge is the model turnback. -/
def farY (s : ℝ) : ℝ := turnWidth (2 * farScale * s)

lemma isTurn_far (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) :
    IsTurn bl bt farX farY fun s => slantHeight bl bt (farX s) (farY s) := by
  obtain ⟨k1, k2⟩ := farScale_bounds
  have hX : ContDiff ℝ ∞ farX :=
    (contDiff_turnX.comp (contDiff_const.mul contDiff_id)).div_const 256
  have hY : ContDiff ℝ ∞ farY := contDiff_turnWidth.comp (contDiff_const.mul contDiff_id)
  have hsq : farScale ^ 2 = 255 := Real.sq_sqrt (by norm_num)
  have e1 : farX 1 = 1 := by
    rw [farX, mul_one, turnX_of_ge (by rw [abs_of_pos (by linarith)]; linarith), hsq]
    norm_num
  have e2 : farX (-1) = 1 := by
    rw [farX, mul_neg, turnX_neg, ← farX, e1]
  refine ⟨⟨⟨hX, hY, contDiff_slantHeight hX hY⟩, ⟨e2, e1⟩, fun s hs => ⟨?_, ?_⟩,
    fun s _ => slantHeight_mem hl ht (abs_turnWidth_le _), fun s _ => ?_, fun s hs => ?_,
    fun s _ hs => ?_⟩, fun s hs => ?_, fun s hs => ⟨turnWidth_of_ge ?_, turnWidth_of_le ?_⟩, ?_⟩
  · rw [farX]; linarith [half_le_turnX (farScale * s)]
  · have h := turnX_le (farScale * s)
    have : (farScale * s) ^ 2 < 255 := by
      rw [mul_pow, hsq]; nlinarith [hs.1, hs.2]
    rw [farX]; linarith
  · show 0 ≤ deriv (fun s => turnWidth (2 * farScale * s)) s
    rw [deriv_comp_scale contDiff_turnWidth]
    exact mul_nonneg (by linarith) (deriv_turnWidth_nonneg _)
  · show 0 < deriv (fun s => turnWidth (2 * farScale * s)) s
    rw [deriv_comp_scale contDiff_turnWidth]
    refine mul_pos (by linarith) (deriv_turnWidth_pos ?_)
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * farScale by linarith)]
    nlinarith [abs_nonneg s]
  · have hd : deriv farX s = farScale * deriv turnX (farScale * s) / 256 := by
      have := ((contDiff_turnX.differentiable (by simp) (farScale * s)).hasDerivAt.comp_of_eq s
        ((hasDerivAt_id' s).const_mul farScale) rfl).div_const 256
      exact (this.congr_deriv (by ring)).deriv
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have := mul_deriv_turnX_pos (mul_ne_zero (show farScale ≠ 0 by linarith) hs0)
    rw [hd]; nlinarith
  · have h := turnX_le (farScale * s)
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    have : (farScale * s) ^ 2 ≤ 1 := by rw [mul_pow, hsq]; nlinarith
    have hx : farX s ≤ 3 / 4 := by rw [farX]; linarith
    exact ⟨hx, Icc_subset_Ioo (by norm_num) (by norm_num)
      (slantHeight_window hx (abs_turnWidth_le _))⟩
  · nlinarith
  · nlinarith
  · rw [e1, e2, slantHeight_one, slantHeight_one, farY, farY, turnWidth_of_le (by linarith),
      turnWidth_of_ge (by linarith), rightHeight_bot, rightHeight_top]
    simp

/-! ### Ovals -/

/-- The height on the oval whose part near the edge is the model turnback. -/
def strandOvalHeight (s : ℝ) : ℝ := 1 / 2 - turnWidth (2 * s) / 4

lemma isOval_strands : IsOval (1 / 256) (1 / 512) (fun s => turnWidth (2 * s))
    strandOvalHeight := by
  have hg : ContDiff ℝ ∞ fun s : ℝ => turnWidth (2 * s) :=
    contDiff_turnWidth.comp (contDiff_const.mul contDiff_id)
  refine ⟨⟨hg, contDiff_const.sub (hg.div_const 4)⟩, by norm_num, fun s _ h => ?_, ?_,
      fun s _ => ?_⟩
  · rcases lt_or_gt_of_ne h with h | h
    · exact mul_pos_of_neg_of_neg h (turnWidth_neg (by linarith))
    · exact mul_pos h (turnWidth_pos (by linarith))
  · rw [deriv_comp_scale contDiff_turnWidth, mul_zero, hasDerivAt_turnWidth_zero.deriv]
    norm_num
  · obtain ⟨h1, h2⟩ := abs_le.1 (abs_turnWidth_le (2 * s))
    simp only [strandOvalHeight, mem_Ioo]
    constructor <;> linarith

lemma isOval_round : IsOval (1 / 256) (1 / 32768) (fun s => s / 4) (fun _ => 1 / 2) := by
  refine ⟨⟨contDiff_id.div_const 4, contDiff_const⟩, by norm_num, fun s _ h => ?_, ?_,
    fun s _ => by norm_num⟩
  · nlinarith [mul_self_pos.2 h]
  · simp

end Canon.Skein.Bigon

end
