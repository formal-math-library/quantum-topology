/-
The plane map and the lift factor between the two levels of a born pair.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Push

/-!
# The plane map of a born pair

The shift of the plane followed by the inverse of the push is a diffeomorphism of the plane without
`-1` onto the plane outside the oval.  Under it the squared length of the born level is a positive
smooth multiple of that of the old level, equal to it near the edge and far out.

## Main definitions

* `HandleCalculus.exchangePlane`, `HandleCalculus.exchangePlaneInv`: the map and its inverse.
* `HandleCalculus.exchangeScale`: the multiple.
-/

noncomputable section

open Set Filter Real Function
open scoped ContDiff Topology

namespace HandleCalculus

/-- The plane without `-1` mapped onto the plane outside the oval. -/
def exchangePlane (p : ℂ) : ℂ := invFunOn ovalPush outsideOval (shift p + 1) - 1

/-- The inverse of the plane map. -/
def exchangePlaneInv (p : ℂ) : ℂ := invFunOn shift univ (ovalPush (p + 1) - 1)

/-- The multiple by which the squared length grows. -/
def exchangeScale (p : ℂ) : ℝ :=
  if sheet p < 1 / 8 then 1 else heightRoot (exchangePlane p) / sheet p

/-- At `-1` the sheet is four thirds. -/
theorem sheet_neg_one : sheet (-1) = 4 / 3 := by norm_num [sheet]

/-- Only `-1` is shifted to `-1`. -/
theorem shift_add_one_ne_zero {p : ℂ} (hp : p ≠ -1) : shift p + 1 ≠ 0 := fun h => by
  refine hp (shift_injective ?_)
  rw [shift_eq_self (by rw [sheet_neg_one]; norm_num : 1 / 4 ≤ sheet (-1))]
  exact eq_neg_of_add_eq_zero_left h

/-- The plane map lands outside the oval and undoes the push. -/
theorem exchangePlane_spec {p : ℂ} (hp : p ≠ -1) :
    exchangePlane p + 1 ∈ outsideOval ∧ ovalPush (exchangePlane p + 1) = shift p + 1 := by
  have h : shift p + 1 ∈ ovalPush '' outsideOval := by
    rw [image_ovalPush]
    exact shift_add_one_ne_zero hp
  rw [exchangePlane, sub_add_cancel]
  exact ⟨invFunOn_mem h, invFunOn_eq h⟩

/-- The plane map is determined by the push. -/
theorem exchangePlane_eq {p q : ℂ} (hp : p ≠ -1) (hq : q + 1 ∈ outsideOval)
    (h : ovalPush (q + 1) = shift p + 1) : exchangePlane p = q :=
  add_right_cancel (injOn_ovalPush (exchangePlane_spec hp).1 hq
    ((exchangePlane_spec hp).2.trans h.symm))

/-- The inverse lands off `-1` and undoes the shift. -/
theorem exchangePlaneInv_spec {q : ℂ} (hq : q + 1 ∈ outsideOval) :
    exchangePlaneInv q ≠ -1 ∧ shift (exchangePlaneInv q) = ovalPush (q + 1) - 1 := by
  have e : shift (exchangePlaneInv q) = ovalPush (q + 1) - 1 :=
    invFunOn_eq (let ⟨a, ha⟩ := shift_surjective _; ⟨a, mem_univ a, ha⟩)
  refine ⟨fun h => ?_, e⟩
  rw [h, shift_eq_self (by rw [sheet_neg_one]; norm_num)] at e
  have h0 : ovalPush (q + 1) = 0 := by linear_combination -e
  obtain ⟨a, ha, hav⟩ := exists_ovalPush_eq_smul hq
  exact smul_ne_zero ha.ne' (ne_zero_of_mem_outsideOval hq) (hav.symm.trans h0)

/-- The inverse is a right inverse. -/
theorem exchangePlane_inv {q : ℂ} (hq : q + 1 ∈ outsideOval) :
    exchangePlane (exchangePlaneInv q) = q := by
  obtain ⟨h1, h2⟩ := exchangePlaneInv_spec hq
  exact exchangePlane_eq h1 hq (by rw [h2, sub_add_cancel])

/-- The inverse is a left inverse. -/
theorem exchangePlaneInv_exchangePlane {p : ℂ} (hp : p ≠ -1) :
    exchangePlaneInv (exchangePlane p) = p := by
  obtain ⟨h1, h2⟩ := exchangePlane_spec hp
  refine shift_injective ((exchangePlaneInv_spec h1).2.trans ?_)
  rw [h2, add_sub_cancel_right]

/-- The plane map is smooth. -/
theorem contDiffAt_exchangePlane {p : ℂ} (hp : p ≠ -1) : ContDiffAt ℝ ∞ exchangePlane p := by
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_outsideOval
    contDiffOn_ovalPush injOn_ovalPush fun v hv =>
      (LinearMap.equivOfDetNeZero _ (det_fderiv_ovalPush_pos hv).ne').bijective
  have hmem : shift p + 1 ∈ ovalPush '' outsideOval := by
    rw [image_ovalPush]
    exact shift_add_one_ne_zero hp
  exact ((hinv.contDiffAt (hopen.mem_nhds hmem)).comp p
    (contDiff_shift.contDiffAt.add contDiffAt_const)).sub contDiffAt_const

/-- The inverse is smooth. -/
theorem contDiffAt_exchangePlaneInv {q : ℂ} (hq : q + 1 ∈ outsideOval) :
    ContDiffAt ℝ ∞ exchangePlaneInv q := by
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ
    contDiff_shift.contDiffOn shift_injective.injOn fun v _ =>
      (LinearMap.equivOfDetNeZero _ (det_fderiv_shift_pos v).ne').bijective
  have hmem : ovalPush (q + 1) - 1 ∈ shift '' univ := by
    rw [image_univ, shift_surjective.range_eq]
    trivial
  exact (hinv.contDiffAt (hopen.mem_nhds hmem)).comp q
    ((ContDiffAt.comp (f := fun q : ℂ => q + 1) q
      (contDiffOn_ovalPush.contDiffAt (isOpen_outsideOval.mem_nhds hq))
      (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const)

/-- Near the edge the plane map is the shift. -/
theorem exchangePlane_eq_shift {p : ℂ} (h : sheet p ≤ 1 / 8) :
    p ≠ -1 ∧ exchangePlane p = shift p := by
  have hp : p ≠ -1 := fun e => by
    rw [e, sheet_neg_one] at h
    norm_num at h
  have h1 : 2 < ‖shift p + 1‖ := by
    have := (Complex.re_le_norm (shift p + 1))
    simp only [Complex.add_re, Complex.one_re] at this
    linarith [(planeHeight_shift h).1]
  have hout : shift p + 1 ∈ outsideOval := .inl (by linarith)
  exact ⟨hp, exchangePlane_eq hp hout (by rw [ovalPush, if_pos (by linarith)])⟩

/-- Where nothing is shifted and nothing pushed the plane map is the identity. -/
theorem exchangePlane_eq_self {p : ℂ} (h : shift p = p) (h5 : 5 / 4 < ‖p + 1‖) :
    exchangePlane p = p := by
  refine exchangePlane_eq (fun e => ?_) (.inl h5) (by rw [ovalPush, if_pos h5, h])
  rw [e, neg_add_cancel, norm_zero] at h5
  norm_num at h5

/-- About `-1` the born function in the squared length. -/
theorem planeHeight_eq_ovalQ {q : ℂ} {Q : ℝ} (h : ‖q‖ ^ 2 + Q ≤ 1024) :
    planeHeight q Q = Q - ovalQ (q + 1) := by
  rw [planeHeight_of_le h, ovalQ, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  ring

/-- Over the image of a point of the old level the born function is negative on the plane. -/
theorem planeHeight_exchangePlane_neg {p : ℂ} (hp : p ≠ -1) (h : 0 < sheet p) :
    planeHeight (exchangePlane p) 0 < 0 := by
  obtain ⟨h1, h2⟩ := exchangePlane_spec hp
  set q := exchangePlane p with hq
  rcases lt_or_ge 1 q.re with hre | hre
  · have hn : 5 / 4 < ‖q + 1‖ := by
      have := Complex.re_le_norm (q + 1)
      simp only [Complex.add_re, Complex.one_re] at this
      linarith
    rw [ovalPush, if_pos hn, add_left_inj] at h2
    have him : q.im = p.im := by rw [h2, shift_im]
    have hlt := shift_re_lt_edge h
    rw [← h2, ← him] at hlt
    have := (lt_edge_iff (show (0 : ℝ) < 1 / 2 by norm_num) hre.le).1 hlt
    rwa [Complex.eta] at this
  rcases lt_or_ge 0 q.re with hre0 | hre0
  · exact planeHeight_zero_neg hre0 hre
  by_contra hge
  obtain ⟨ha, hb⟩ := near_of_planeHeight_zero_nonneg hre0 (not_lt.1 hge)
  have hn2 : ‖q + 1‖ < 2 := by
    have e : ‖q + 1‖ ^ 2 = (q.re + 1) ^ 2 + q.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    nlinarith [norm_nonneg (q + 1)]
  have hsmall : ‖q‖ ^ 2 + 0 ≤ 1024 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hpos := (mem_outsideOval_of_lt_two h1 hn2).2
  rw [planeHeight_eq_ovalQ hsmall] at hge
  linarith

/-- The squared length on the born level is the multiple of that on the old one. -/
theorem exchangeScale_spec {p : ℂ} (hp : p ≠ -1) :
    0 < exchangeScale p ∧ planeHeight (exchangePlane p) (exchangeScale p * sheet p) = 0 := by
  by_cases h : sheet p < 1 / 8
  · rw [exchangeScale, if_pos h, one_mul, (exchangePlane_eq_shift h.le).2]
    exact ⟨one_pos, (planeHeight_shift h.le).2⟩
  · have h0 : 0 < sheet p := by linarith
    obtain ⟨hpos, heq⟩ := heightRoot_spec (planeHeight_exchangePlane_neg hp h0)
    rw [exchangeScale, if_neg h, div_mul_cancel₀ _ h0.ne']
    exact ⟨div_pos hpos h0, heq⟩

/-- The multiple is the only one. -/
theorem exchangeScale_eq {p : ℂ} (hp : p ≠ -1) (h : 0 < sheet p) {m : ℝ} (hm : 0 ≤ m)
    (e : planeHeight (exchangePlane p) (m * sheet p) = 0) : exchangeScale p = m := by
  obtain ⟨h1, h2⟩ := exchangeScale_spec hp
  exact mul_right_cancel₀ h.ne' ((strictMonoOn_planeHeight _).injOn
    (mul_nonneg h1.le h.le) (mul_nonneg hm h.le) (h2.trans e.symm))

/-- The multiple is smooth. -/
theorem contDiffAt_exchangeScale {p : ℂ} (hp : p ≠ -1) : ContDiffAt ℝ ∞ exchangeScale p := by
  rcases lt_or_ge (sheet p) (1 / 8) with h | h
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (1 : ℝ)) ?_
    filter_upwards [(isOpen_lt contDiff_sheet.continuous continuous_const).mem_nhds h] with u hu
    exact if_pos hu
  · have h0 : 0 < sheet p := by linarith
    have hr : ContDiffAt ℝ ∞ (fun u => heightRoot (exchangePlane u) / sheet u) p :=
      (ContDiffAt.comp (g := heightRoot) p
        (contDiffAt_heightRoot (planeHeight_exchangePlane_neg hp h0))
        (contDiffAt_exchangePlane hp)).div contDiff_sheet.contDiffAt h0.ne'
    refine hr.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const contDiff_sheet.continuous).mem_nhds h0,
      isOpen_compl_singleton.mem_nhds hp] with u hu hu'
    obtain ⟨hpos, heq⟩ := heightRoot_spec (planeHeight_exchangePlane_neg hu' hu)
    exact exchangeScale_eq hu' hu (div_pos hpos hu).le (by rwa [div_mul_cancel₀ _ hu.ne'])

/-- Right of the axis the born function rises with every squared length. -/
theorem strictMono_planeHeight {q : ℂ} (hq : 0 ≤ q.re) : StrictMono (planeHeight q) :=
  strictMono_of_deriv_pos fun Q => by
    rw [(hasDerivAt_planeHeight q Q).deriv]
    have : 0 ≤ deriv smoothTransition (2 - (‖q‖ ^ 2 + Q) / 1024) :=
      smoothTransition.monotone.deriv_nonneg
    positivity

/-- Points of the born level come from points of the old one. -/
theorem sheet_exchangePlaneInv {q : ℂ} {Q : ℝ} (hq : q + 1 ∈ outsideOval) (hQ : 0 ≤ Q)
    (h : planeHeight q Q = 0) :
    exchangeScale (exchangePlaneInv q) * sheet (exchangePlaneInv q) = Q := by
  obtain ⟨hp, -⟩ := exchangePlaneInv_spec hq
  have hqe := exchangePlane_inv hq
  set p := exchangePlaneInv q
  obtain ⟨hpos, heq⟩ := exchangeScale_spec hp
  rw [hqe] at heq
  rcases lt_or_ge (sheet p) 0 with hs | hs
  · have hre : 0 ≤ q.re := by
      rw [← hqe, (exchangePlane_eq_shift (show sheet p ≤ 1 / 8 by linarith)).2]
      linarith [(planeHeight_shift (show sheet p ≤ 1 / 8 by linarith)).1]
    exact (strictMono_planeHeight hre).injective (heq.trans h.symm)
  · exact (strictMonoOn_planeHeight q).injOn (mul_nonneg hpos.le hs) hQ (heq.trans h.symm)

/-- Far out on the old level nothing moves. -/
theorem exchange_eq_self_of_far {p : ℂ} (h0 : 0 ≤ sheet p) (h : 3600 ≤ ‖p‖ ^ 2 + sheet p) :
    p ≠ -1 ∧ exchangePlane p = p ∧ exchangeScale p = 1 := by
  have hn : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hcut : planeHeight p (sheet p) = 0 := by
    rw [planeHeight_of_ge (by linarith), sheet]
    ring
  have h5 : 5 / 4 < ‖p + 1‖ := by
    by_contra! hle
    have e : ‖p + 1‖ ^ 2 = (p.re + 1) ^ 2 + p.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have hsq : (p.re + 1) ^ 2 + p.im ^ 2 ≤ 25 / 16 := by nlinarith [norm_nonneg (p + 1)]
    have hb : -9 / 4 ≤ p.re ∧ p.re ≤ 1 / 4 := by
      constructor <;> nlinarith [sq_nonneg p.im]
    rw [sheet] at h
    nlinarith [sq_nonneg p.im, mul_nonneg (sub_nonneg.2 hb.1) (sub_nonneg.2 hb.2),
      sq_nonneg p.re]
  have hshift : shift p = p := by
    rcases le_or_gt (1 / 4) (sheet p) with hs | hs
    · exact shift_eq_self hs
    have hre : 1 ≤ p.re := by
      by_contra! hlt
      rw [sheet] at h0 hs h
      rcases le_or_gt 0 p.re with hp0 | hp0
      · nlinarith [sq_nonneg p.re, mul_nonneg hp0 (sq_nonneg p.re)]
      · nlinarith [sq_nonneg p.im, mul_pos (neg_pos.2 hp0) (neg_pos.2 hp0), sq_nonneg (p.re + 1)]
    have he : p.re = edge p.im (sheet p) :=
      eq_edge (show sheet p < 1 / 2 by linarith) hre (by rw [Complex.eta]; exact hcut)
    refine Complex.ext ?_ rfl
    simp [shift, ← he]
  have hD := exchangePlane_eq_self hshift h5
  have hp : p ≠ -1 := fun e => by
    rw [e, neg_add_cancel, norm_zero] at h5
    norm_num at h5
  refine ⟨hp, hD, ?_⟩
  rcases lt_or_ge (sheet p) (1 / 8) with hs | hs
  · exact if_pos hs
  · exact exchangeScale_eq hp (by linarith) zero_le_one (by rw [hD, one_mul]; exact hcut)

end HandleCalculus

end
