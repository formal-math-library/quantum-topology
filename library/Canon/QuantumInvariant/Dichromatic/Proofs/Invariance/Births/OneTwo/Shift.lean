/-
The shift of the plane carrying the old edge onto the outer edge.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Edge
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The shift of the plane

Along each horizontal line the plane is moved so that near the edge of the old level the squared
length of the other coordinate is kept exactly on the outer sheet of the born level, and that
nothing moves where this length is at least one quarter.

## Main definitions

* `HandleCalculus.sheet p`: the squared length of the old level over `p`.
* `HandleCalculus.shift`: the shift, a diffeomorphism of the plane.
-/

noncomputable section

open Set Filter Real Function
open scoped ContDiff Topology

namespace HandleCalculus

/-- The squared length of the level of `birthFlat` over the plane point `p`. -/
def sheet (p : ℂ) : ℝ := p.im ^ 2 - p.re ^ 3 / 3 - p.re

/-- The shift of the plane onto the outer sheet. -/
def shift (p : ℂ) : ℂ :=
  ⟨p.re + smoothTransition (2 - 8 * sheet p) * (edge p.im (sheet p) - p.re), p.im⟩

/-- The determinant of a real linear map of the plane. -/
theorem det_planeMap (L : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.det L = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]

/-- The sheet is smooth. -/
theorem contDiff_sheet : ContDiff ℝ ∞ sheet :=
  ((Complex.imCLM.contDiff.pow 2).sub ((Complex.reCLM.contDiff.pow 3).div_const 3)).sub
    Complex.reCLM.contDiff

/-- Along horizontal lines the sheet falls. -/
theorem hasDerivAt_sheet (x y : ℝ) : HasDerivAt (fun x => sheet ⟨x, y⟩) (-(x ^ 2 + 1)) x :=
  (((((hasDerivAt_id' x).pow 3).div_const 3).const_sub (y ^ 2)).sub
    (hasDerivAt_id' x)).congr_deriv (by simp; ring)

/-- Along horizontal lines the sheet falls strictly. -/
theorem sheet_strictAnti (y : ℝ) : StrictAnti fun x => sheet ⟨x, y⟩ :=
  strictAnti_of_deriv_neg fun x => by
    rw [(hasDerivAt_sheet x y).deriv]
    have := sq_nonneg x
    linarith

/-- Every value of the sheet is taken on every horizontal line. -/
theorem exists_sheet_eq (y c : ℝ) : ∃ x, sheet ⟨x, y⟩ = c := by
  set B := |y ^ 2 - c| + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (abs_nonneg _)
  have hc : (fun x => sheet ⟨x, y⟩) B < c ∧ c < (fun x => sheet ⟨x, y⟩) (-B) := by
    have h3 : 0 ≤ B ^ 3 := by positivity
    have h1 := le_abs_self (y ^ 2 - c)
    have h2 := neg_abs_le (y ^ 2 - c)
    have he : B = |y ^ 2 - c| + 1 := rfl
    constructor <;> simp only [sheet] <;> nlinarith
  obtain ⟨x, -, e⟩ := intermediate_value_Icc' (show -B ≤ B by linarith)
    (fun x _ => (hasDerivAt_sheet x y).continuousAt.continuousWithinAt) ⟨hc.1.le, hc.2.le⟩
  exact ⟨x, e⟩

/-- The shift keeps the second coordinate. -/
@[simp] theorem shift_im (p : ℂ) : (shift p).im = p.im := rfl

/-- Where the sheet is at least one quarter nothing moves. -/
theorem shift_eq_self {p : ℂ} (h : 1 / 4 ≤ sheet p) : shift p = p :=
  Complex.ext (by simp [shift, smoothTransition.zero_of_nonpos (by linarith : 2 - 8 * sheet p ≤ 0)])
    rfl

/-- Near the edge the shift is onto the outer sheet. -/
theorem shift_re_eq_edge {p : ℂ} (h : sheet p ≤ 1 / 8) :
    (shift p).re = edge p.im (sheet p) := by
  simp [shift, smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 8 * sheet p)]

/-- Near the edge the squared length is that of the born level. -/
theorem planeHeight_shift {p : ℂ} (h : sheet p ≤ 1 / 8) :
    1 < (shift p).re ∧ planeHeight (shift p) (sheet p) = 0 := by
  obtain ⟨h1, h2⟩ := edge_spec p.im (show sheet p < 1 / 2 by linarith)
  refine ⟨shift_re_eq_edge h ▸ h1, ?_⟩
  rwa [show shift p = ⟨edge p.im (sheet p), p.im⟩ from Complex.ext (shift_re_eq_edge h) rfl]

/-- The outer sheet lies outside the old one. -/
theorem re_le_edge {p : ℂ} (h : sheet p < 1 / 2) : p.re ≤ edge p.im (sheet p) := by
  obtain ⟨h1, h2⟩ := edge_spec p.im h
  rcases le_or_gt p.re 1 with hp | hp
  · exact hp.trans h1.le
  refine ((planeHeight_mk_strictMonoOn p.im (sheet p)).le_iff_le hp.le h1.le).1 ?_
  refine le_of_le_of_eq ?_ h2.symm
  simp only [Complex.eta, planeHeight, sheet]
  nlinarith [smoothTransition.nonneg
    (2 - (‖p‖ ^ 2 + (p.im ^ 2 - p.re ^ 3 / 3 - p.re)) / 1024)]

/-- The shift is smooth. -/
theorem contDiff_shift : ContDiff ℝ ∞ shift := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge (sheet p) (1 / 2) with h | h
  · have he : ContDiffAt ℝ ∞ (fun p : ℂ => edge p.im (sheet p)) p :=
      ContDiffAt.comp (g := fun v : ℝ × ℝ => edge v.1 v.2)
        (f := fun p : ℂ => (p.im, sheet p)) p (contDiffAt_edge (z := (p.im, sheet p)) h)
        ((Complex.imCLM.contDiff.prodMk contDiff_sheet).contDiffAt)
    have hre : ContDiffAt ℝ ∞ (fun p : ℂ => p.re) p := Complex.reCLM.contDiff.contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun p : ℂ =>
        p.re + smoothTransition (2 - 8 * sheet p) * (edge p.im (sheet p) - p.re)) p :=
      hre.add ((smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul contDiff_sheet))).contDiffAt.mul (he.sub hre))
    have e : shift = fun p : ℂ => Complex.equivRealProdCLM.symm
        (p.re + smoothTransition (2 - 8 * sheet p) * (edge p.im (sheet p) - p.re), p.im) :=
      funext fun q => Complex.ext (by simp [shift]) (by simp [shift])
    rw [e]
    exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt).comp p
      (h1.prodMk Complex.imCLM.contDiff.contDiffAt)
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const contDiff_sheet.continuous).mem_nhds
      (show 1 / 4 < sheet p by linarith)] with q hq
    exact shift_eq_self (le_of_lt hq)

/-- Along horizontal lines the shift has positive slope. -/
theorem exists_hasDerivAt_shift (x y : ℝ) :
    ∃ d > 0, HasDerivAt (fun x => (shift ⟨x, y⟩).re) d x := by
  set p : ℂ := ⟨x, y⟩ with hp
  rcases lt_or_ge (sheet p) (1 / 2) with h | h
  · obtain ⟨d, hd, hE⟩ := exists_hasDerivAt_edge y h
    have hh := hasDerivAt_sheet x y
    set s := deriv smoothTransition (2 - 8 * sheet p)
    set b := smoothTransition (2 - 8 * sheet p) with hb
    have hs : 0 ≤ s := smoothTransition.monotone.deriv_nonneg
    have hσ : HasDerivAt (fun x => smoothTransition (2 - 8 * sheet ⟨x, y⟩))
        (s * (8 * (x ^ 2 + 1))) x :=
      ((smoothTransition.contDiffAt.differentiableAt (n := 1) one_ne_zero).hasDerivAt.comp x
        ((hh.const_mul 8).const_sub 2)).congr_deriv (by ring)
    refine ⟨1 + (s * (8 * (x ^ 2 + 1)) * (edge y (sheet p) - x) +
      b * (d * -(x ^ 2 + 1) - 1)), ?_,
      (hasDerivAt_id' x).add (hσ.mul
        ((HasDerivAt.comp (h := fun x => sheet ⟨x, y⟩) x hE hh).sub (hasDerivAt_id' x)))⟩
    have hle : x ≤ edge y (sheet p) := re_le_edge h
    have hb0 : 0 ≤ b := smoothTransition.nonneg _
    have hb1 : b ≤ 1 := smoothTransition.le_one _
    have h8 : 0 ≤ s * (8 * (x ^ 2 + 1)) * (edge y (sheet p) - x) :=
      mul_nonneg (mul_nonneg hs (by positivity)) (sub_nonneg.2 hle)
    have hd' : 0 < d * -(x ^ 2 + 1) := mul_pos_of_neg_of_neg hd (by nlinarith)
    rcases eq_or_lt_of_le hb1 with hb1' | hb1'
    · rw [hb1']
      linarith
    · nlinarith [mul_nonneg hb0 hd'.le]
  · refine ⟨1, one_pos, (hasDerivAt_id' x).congr_of_eventuallyEq ?_⟩
    filter_upwards [(hasDerivAt_sheet x y).continuousAt.eventually
      (eventually_gt_nhds (show 1 / 4 < sheet p by linarith))] with z hz
    simp [shift_eq_self hz.le]

/-- Along horizontal lines the shift rises strictly. -/
theorem shift_re_strictMono (y : ℝ) : StrictMono fun x => (shift ⟨x, y⟩).re :=
  strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_shift x y
    rw [h.deriv]
    exact hd

/-- The shift is injective. -/
theorem shift_injective : Injective shift := fun p q h => by
  have him : p.im = q.im := (congrArg Complex.im h : (shift p).im = (shift q).im)
  refine Complex.ext ((shift_re_strictMono p.im).injective ?_) him
  show (shift ⟨p.re, p.im⟩).re = (shift ⟨q.re, p.im⟩).re
  rw [him, Complex.eta, ← him, Complex.eta, h]

/-- The shift is onto. -/
theorem shift_surjective : Surjective shift := fun q => by
  have hcont : Continuous fun x => (shift ⟨x, q.im⟩).re := by
    rw [continuous_iff_continuousAt]
    exact fun x => (exists_hasDerivAt_shift x q.im).choose_spec.2.continuousAt
  -- a preimage further left
  obtain ⟨a, ha⟩ : ∃ a, (shift ⟨a, q.im⟩).re ≤ q.re := by
    obtain ⟨c, hc⟩ := exists_sheet_eq q.im (max (1 / 4) (sheet q))
    refine ⟨c, ?_⟩
    rw [shift_eq_self (hc ▸ le_max_left _ _)]
    exact (sheet_strictAnti q.im).le_iff_ge.1 (hc ▸ le_max_right _ _ :
      sheet ⟨q.re, q.im⟩ ≤ sheet ⟨c, q.im⟩)
  -- and one further right
  obtain ⟨b, hb⟩ : ∃ b, q.re ≤ (shift ⟨b, q.im⟩).re := by
    set x := max 2 q.re
    set Q := min 0 (-(x ^ 3 / 3 + x + 1)) with hQ
    obtain ⟨b, hbQ⟩ := exists_sheet_eq q.im Q
    refine ⟨b, ?_⟩
    have hQ0 : Q < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    rw [shift_re_eq_edge (by rw [hbQ]; exact (min_le_left _ _).trans (by norm_num)), hbQ]
    refine (le_max_right 2 q.re).trans ((lt_edge_iff hQ0 ?_).2 ?_).le
    · exact le_trans one_le_two (le_max_left _ _)
    · simp only [planeHeight]
      nlinarith [min_le_right (0 : ℝ) (-(x ^ 3 / 3 + x + 1)), sq_nonneg q.im, le_max_left 2 q.re,
        smoothTransition.nonneg (2 - (‖(⟨x, q.im⟩ : ℂ)‖ ^ 2 + Q) / 1024)]
  obtain ⟨x, e⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨⟨x, q.im⟩, Complex.ext e rfl⟩

/-- The shift preserves the orientation of the plane. -/
theorem det_fderiv_shift_pos (p : ℂ) :
    0 < LinearMap.det (fderiv ℝ shift p : ℂ →ₗ[ℝ] ℂ) := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_shift p.re p.im
  have hs := (contDiff_shift.differentiable (by simp) p).hasFDerivAt
  have h1 : (fderiv ℝ shift p 1).re = d := by
    have hline : HasDerivAt (fun x : ℝ => (⟨x, p.im⟩ : ℂ)) 1 p.re :=
      (((hasDerivAt_id' p.re).ofReal_comp).add_const ((p.im : ℂ) * Complex.I)).congr_of_eventuallyEq
        (.of_forall fun x => Complex.ext (by simp) (by simp))
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.re
      (hs.comp_hasDerivAt_of_eq p.re hline (Complex.eta p).symm)).unique h
  have him : ∀ v, (fderiv ℝ shift p v).im = v.im := fun v =>
    DFunLike.congr_fun ((Complex.imCLM.hasFDerivAt.comp p hs).unique
      (Complex.imCLM.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun q => shift_im q))) v
  rw [det_planeMap]
  simp only [ContinuousLinearMap.coe_coe, h1, him, Complex.one_im, Complex.I_im]
  linarith

/-- Where the old level is met the shift stays inside the born one. -/
theorem shift_re_lt_edge {p : ℂ} (h : 0 < sheet p) : (shift p).re < edge p.im 0 := by
  obtain ⟨x, hx⟩ := exists_sheet_eq p.im 0
  have hlt : p.re < x := (sheet_strictAnti p.im).lt_iff_gt.1 (by rw [hx, Complex.eta]; exact h)
  have e := shift_re_eq_edge (p := ⟨x, p.im⟩) (by rw [hx]; norm_num)
  rw [hx] at e
  exact e ▸ shift_re_strictMono p.im hlt

end HandleCalculus

end
