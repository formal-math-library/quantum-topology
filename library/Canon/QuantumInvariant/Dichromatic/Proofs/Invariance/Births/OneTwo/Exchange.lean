/-
The exchange of the level across a birth of indices one and two in the chart.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Plane
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The exchange in the chart of a birth

The plane map, lifted with the root of its multiple, is a diffeomorphism of open sets of four-space
that carries the level of `birthFlat` without a round circle onto the level of `birthHeight`
without the oval, is the identity on the levels beyond the radius sixty, keeps the orientation and
carries the upper side to the upper side.

## Main definitions

* `HandleCalculus.birthRing`, `HandleCalculus.birthOval`: the circle and the oval.
* `HandleCalculus.exchangeMap`, `HandleCalculus.exchangeInv`: the map and its inverse.
-/

noncomputable section

open Set Filter Real Function
open Kirby Kirby.Straightening
open scoped ContDiff Topology

namespace HandleCalculus

/-- The four-space of the chart. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The circle of the old level over `-1`. -/
def birthRing : Set E4 := {q | Cerf.birthFlat q = 0 ∧ firstCoord q = -1}

/-- The oval of the born level. -/
def birthOval : Set E4 :=
  {q | Cerf.birthHeight q = 0 ∧ secondCoord q = 0 ∧ ‖firstCoord q + 1‖ ≤ 5 / 4}

/-- The exchange. -/
def exchangeMap (q : E4) : E4 :=
  Straightening.join (exchangePlane (firstCoord q))
    (√(exchangeScale (firstCoord q)) • secondCoord q)

/-- Its inverse. -/
def exchangeInv (q : E4) : E4 :=
  Straightening.join (exchangePlaneInv (firstCoord q))
    ((√(exchangeScale (exchangePlaneInv (firstCoord q))))⁻¹ • secondCoord q)

/-- On the level of `birthFlat` the squared length is the sheet. -/
theorem sheet_eq_of_birthFlat {q : E4} (h : Cerf.birthFlat q = 0) :
    ‖secondCoord q‖ ^ 2 = sheet (firstCoord q) := by
  rw [← join_coords q, birthFlat_join] at h
  rw [sheet]
  linarith

/-- The born function through the plane height. -/
theorem birthHeight_eq (q : E4) :
    Cerf.birthHeight q = planeHeight (firstCoord q) (‖secondCoord q‖ ^ 2) := by
  conv_lhs => rw [← join_coords q]
  exact birthHeight_join _ _

/-- Off the circle the level lies in the domain. -/
theorem firstCoord_ne {q : E4} (h : Cerf.birthFlat q = 0) (hr : q ∉ birthRing) :
    firstCoord q ≠ -1 := fun e => hr ⟨h, e⟩

/-- The exchange lands on the born level off the oval. -/
theorem exchangeMap_mem {q : E4} (h : Cerf.birthFlat q = 0) (hr : q ∉ birthRing) :
    Cerf.birthHeight (exchangeMap q) = 0 ∧ exchangeMap q ∉ birthOval ∧
      firstCoord (exchangeMap q) + 1 ∈ outsideOval := by
  have hp := firstCoord_ne h hr
  obtain ⟨hm, he⟩ := exchangeScale_spec hp
  have hD := (exchangePlane_spec hp).1
  set p := firstCoord q
  have hQ : ‖√(exchangeScale p) • secondCoord q‖ ^ 2 = exchangeScale p * sheet p := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt hm.le,
      sheet_eq_of_birthFlat h]
  refine ⟨by rw [exchangeMap, birthHeight_join, hQ, he], ?_, by rwa [exchangeMap, firstCoord_join]⟩
  rintro ⟨h1, h2, h3⟩
  rw [birthHeight_eq, h2, exchangeMap, firstCoord_join] at h1
  rw [exchangeMap, firstCoord_join] at h3
  have hsmall : ‖exchangePlane p‖ ^ 2 + 0 ≤ 1024 := by
    have := norm_sub_le (exchangePlane p + 1) 1
    simp only [add_sub_cancel_right, norm_one] at this
    nlinarith [norm_nonneg (exchangePlane p)]
  rw [norm_zero, zero_pow two_ne_zero, planeHeight_eq_ovalQ hsmall] at h1
  have := (mem_outsideOval_of_lt_two hD (by linarith)).2
  linarith

/-- Off the oval the born level lies in the domain of the inverse. -/
theorem mem_outsideOval_of_birthHeight {q : E4} (h : Cerf.birthHeight q = 0) (ho : q ∉ birthOval) :
    firstCoord q + 1 ∈ outsideOval := by
  rcases lt_or_ge (5 / 4) ‖firstCoord q + 1‖ with h5 | h5
  · exact .inl h5
  set p := firstCoord q
  set Q := ‖secondCoord q‖ ^ 2 with hQdef
  have hn : ‖p‖ ≤ 9 / 4 := by
    have := norm_sub_le (p + 1) 1
    simp only [add_sub_cancel_right, norm_one] at this
    linarith
  have h' : planeHeight p Q = 0 := birthHeight_eq q ▸ h
  rcases le_or_gt (‖p‖ ^ 2 + Q) 1024 with hs | hs
  · rw [planeHeight_eq_ovalQ hs, sub_eq_zero] at h'
    have hQ : 0 ≤ Q := sq_nonneg _
    refine .inr ⟨?_, ?_⟩
    · by_contra! hle
      linarith [ovalQ_neg hle]
    · refine lt_of_le_of_ne (h' ▸ hQ) fun e => ho ⟨h, ?_, h5⟩
      have : Q = 0 := h'.trans e.symm
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · exfalso
    have hre := abs_le.1 ((Complex.abs_re_le_norm p).trans hn)
    have him := abs_le.1 ((Complex.abs_im_le_norm p).trans hn)
    have hσ := smoothTransition.le_one (2 - (‖p‖ ^ 2 + Q) / 1024)
    have hσ0 := smoothTransition.nonneg (2 - (‖p‖ ^ 2 + Q) / 1024)
    rw [planeHeight] at h'
    have hcube : -(729 / 64) ≤ p.re ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hre.1) (sq_nonneg (p.re - 9 / 8)),
        sub_nonneg.2 hre.1]
    have him2 : p.im ^ 2 ≤ 81 / 16 := by nlinarith [him.1, him.2]
    nlinarith [pow_le_pow_left₀ (norm_nonneg p) hn 2,
      mul_le_mul_of_nonneg_left hre.2 hσ0, mul_le_mul_of_nonneg_left hre.1 hσ0]

/-- The inverse lands on the old level off the circle. -/
theorem exchangeInv_mem {q : E4} (h : Cerf.birthHeight q = 0) (ho : q ∉ birthOval) :
    Cerf.birthFlat (exchangeInv q) = 0 ∧ exchangeInv q ∉ birthRing := by
  have hq := mem_outsideOval_of_birthHeight h ho
  obtain ⟨hp, -⟩ := exchangePlaneInv_spec hq
  have hm := (exchangeScale_spec hp).1
  have hs := sheet_exchangePlaneInv hq (sq_nonneg ‖secondCoord q‖) (birthHeight_eq q ▸ h)
  refine ⟨?_, fun hr => hp (by simpa [exchangeInv] using hr.2)⟩
  rw [exchangeInv, birthFlat_join, norm_smul, mul_pow, norm_inv,
    Real.norm_of_nonneg (sqrt_nonneg _), inv_pow, sq_sqrt hm.le, ← hs,
    inv_mul_cancel_left₀ hm.ne', sheet]
  ring

/-- The inverse undoes the exchange. -/
theorem exchangeInv_exchangeMap {q : E4} (hq : firstCoord q ≠ -1) :
    exchangeInv (exchangeMap q) = q := by
  rw [exchangeInv, exchangeMap, firstCoord_join, secondCoord_join,
    exchangePlaneInv_exchangePlane hq, smul_smul,
    inv_mul_cancel₀ (sqrt_pos.2 (exchangeScale_spec hq).1).ne', one_smul, join_coords]

/-- The exchange undoes the inverse. -/
theorem exchangeMap_exchangeInv {q : E4} (hq : firstCoord q + 1 ∈ outsideOval) :
    exchangeMap (exchangeInv q) = q := by
  rw [exchangeInv, exchangeMap, firstCoord_join, secondCoord_join, exchangePlane_inv hq, smul_smul,
    mul_inv_cancel₀ (sqrt_pos.2 (exchangeScale_spec (exchangePlaneInv_spec hq).1).1).ne', one_smul,
    join_coords]

/-- The exchange is smooth. -/
theorem contDiffAt_exchangeMap {q : E4} (hq : firstCoord q ≠ -1) :
    ContDiffAt ℝ ∞ exchangeMap q := by
  have hs : ContDiffAt ℝ ∞ (fun v : E4 => √(exchangeScale (firstCoord v))) q :=
    (ContDiffAt.comp (g := exchangeScale) q (contDiffAt_exchangeScale hq)
      contDiff_firstCoord.contDiffAt).sqrt (exchangeScale_spec hq).1.ne'
  exact contDiff_join.contDiffAt.comp q
    ((ContDiffAt.comp (g := exchangePlane) q (contDiffAt_exchangePlane hq)
      contDiff_firstCoord.contDiffAt).prodMk (hs.smul contDiff_secondCoord.contDiffAt))

/-- The inverse is smooth. -/
theorem contDiffAt_exchangeInv {q : E4} (hq : firstCoord q + 1 ∈ outsideOval) :
    ContDiffAt ℝ ∞ exchangeInv q := by
  have hi : ContDiffAt ℝ ∞ (fun v : E4 => exchangePlaneInv (firstCoord v)) q :=
    ContDiffAt.comp (g := exchangePlaneInv) q (contDiffAt_exchangePlaneInv hq)
      contDiff_firstCoord.contDiffAt
  have hp := (exchangePlaneInv_spec hq).1
  have hs : ContDiffAt ℝ ∞
      (fun v : E4 => (√(exchangeScale (exchangePlaneInv (firstCoord v))))⁻¹) q :=
    ((ContDiffAt.comp (g := exchangeScale) q (contDiffAt_exchangeScale hp) hi).sqrt
      (exchangeScale_spec hp).1.ne').inv (sqrt_pos.2 (exchangeScale_spec hp).1).ne'
  exact contDiff_join.contDiffAt.comp q (hi.prodMk (hs.smul contDiff_secondCoord.contDiffAt))

/-- Beyond the radius sixty the old level stays. -/
theorem exchangeMap_eq_self_of_far {q : E4} (h : Cerf.birthFlat q = 0) (hn : 60 ≤ ‖q‖) :
    q ∉ birthRing ∧ exchangeMap q = q := by
  have hs := sheet_eq_of_birthFlat h
  obtain ⟨hp, hD, hm⟩ := exchange_eq_self_of_far (hs ▸ sq_nonneg _)
    (by rw [← hs, ← Kirby.Straightening.norm_sq_eq]; nlinarith)
  exact ⟨fun hr => hp hr.2, by rw [exchangeMap, hD, hm, sqrt_one, one_smul, join_coords]⟩

/-- Beyond the radius sixty the born level stays. -/
theorem exchangeInv_eq_self_of_far {q : E4} (h : Cerf.birthHeight q = 0) (hn : 60 ≤ ‖q‖) :
    q ∉ birthOval ∧ exchangeInv q = q := by
  have hflat : Cerf.birthFlat q = 0 := by
    rw [Cerf.birthHeight, Cerf.birthCutoff,
      smoothTransition.zero_of_nonpos (by nlinarith : 2 - ‖q‖ ^ 2 / 1024 ≤ 0)] at h
    simpa using h
  obtain ⟨hr, he⟩ := exchangeMap_eq_self_of_far hflat hn
  refine ⟨fun ho => (exchangeMap_mem hflat hr).2.1 (by rwa [he]), ?_⟩
  conv_lhs => rw [← he]
  exact exchangeInv_exchangeMap (firstCoord_ne hflat hr)

/-- The exchange keeps the ball of radius sixty. -/
theorem norm_exchangeMap_lt {q : E4} (h : Cerf.birthFlat q = 0) (hr : q ∉ birthRing)
    (hn : ‖q‖ < 60) : ‖exchangeMap q‖ < 60 := by
  by_contra! hge
  have e := (exchangeInv_eq_self_of_far (exchangeMap_mem h hr).1 hge).2
  rw [exchangeInv_exchangeMap (firstCoord_ne h hr)] at e
  rw [← e] at hge
  linarith

/-- The inverse keeps the ball of radius sixty. -/
theorem norm_exchangeInv_lt {q : E4} (h : Cerf.birthHeight q = 0) (ho : q ∉ birthOval)
    (hn : ‖q‖ < 60) : ‖exchangeInv q‖ < 60 := by
  by_contra! hge
  have e := (exchangeMap_eq_self_of_far (exchangeInv_mem h ho).1 hge).2
  rw [exchangeMap_exchangeInv (mem_outsideOval_of_birthHeight h ho)] at e
  rw [← e] at hge
  linarith

/-- The exchange preserves the orientation. -/
theorem det_fderiv_exchangeMap_pos {q : E4} (hq : firstCoord q ≠ -1) :
    0 < (fderiv ℝ exchangeMap q).det := by
  set U : Set E4 := {v | firstCoord v ≠ -1}
  have hU : IsOpen U := isOpen_ne_fun contDiff_firstCoord.continuous continuous_const
  have hne : ∀ v ∈ U, (fderiv ℝ exchangeMap v).det ≠ 0 := fun v hv h0 => by
    obtain ⟨x, hx, hx'⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    refine hx' ?_
    have hmem : firstCoord (exchangeMap v) + 1 ∈ outsideOval := by
      rw [exchangeMap, firstCoord_join]
      exact (exchangePlane_spec hv).1
    have hcomp := ((contDiffAt_exchangeInv hmem).differentiableAt (by simp)).hasFDerivAt.comp v
      ((contDiffAt_exchangeMap hv).differentiableAt (by simp)).hasFDerivAt
    have hid := hcomp.unique ((hasFDerivAt_id v).congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hv] with u hu using exchangeInv_exchangeMap hu))
    have := DFunLike.congr_fun hid x
    simpa [show fderiv ℝ exchangeMap v x = 0 from hx] using this.symm
  have hcont : ContinuousOn (fun v => (fderiv ℝ exchangeMap v).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (ContDiffOn.continuousOn_fderiv_of_isOpen
        (fun v hv => (contDiffAt_exchangeMap hv).contDiffWithinAt) hU (by simp))
  have hconn : IsPreconnected U := by
    have hc : IsPreconnected (({(-1 : ℂ)}ᶜ : Set ℂ) ×ˢ (univ : Set ℂ)) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected.prod
        isPreconnected_univ
    convert hc.image (fun x => Straightening.join x.1 x.2) contDiff_join.continuous.continuousOn
    ext v
    refine ⟨fun hv => ⟨(firstCoord v, secondCoord v), ⟨hv, trivial⟩, join_coords v⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    simpa [U] using hx.1
  -- far out on the negative axis nothing moves
  set p₀ : ℂ := -60
  have hid : exchangeMap =ᶠ[𝓝 (Straightening.join p₀ 0)] id := by
    have hev : ∀ᶠ v in 𝓝 (Straightening.join p₀ 0),
        2048 < ‖firstCoord v‖ ^ 2 ∧ 1 / 4 < sheet (firstCoord v) ∧ 2 < ‖firstCoord v + 1‖ := by
      refine (IsOpen.inter (isOpen_lt continuous_const
        (contDiff_firstCoord.continuous.norm.pow 2)) (IsOpen.inter
          (isOpen_lt continuous_const
            (contDiff_sheet.continuous.comp contDiff_firstCoord.continuous))
          (isOpen_lt continuous_const
            (contDiff_firstCoord.continuous.add continuous_const).norm))).mem_nhds ?_
      simp [p₀, sheet, show ((-60 : ℂ) + 1) = -59 by norm_num]
      norm_num
    filter_upwards [hev] with v hv
    set p := firstCoord v
    have hp : p ≠ -1 := fun e => by
      have := hv.2.2
      rw [e, neg_add_cancel, norm_zero] at this
      linarith
    have hD := exchangePlane_eq_self (shift_eq_self hv.2.1.le) (by linarith [hv.2.2])
    have hm : exchangeScale p = 1 := exchangeScale_eq hp (by linarith [hv.2.1]) zero_le_one (by
      rw [hD, one_mul, planeHeight_of_ge (by linarith [hv.1, hv.2.1]), sheet]
      ring)
    show Straightening.join (exchangePlane p) (√(exchangeScale p) • secondCoord v) = v
    rw [hD, hm, sqrt_one, one_smul, join_coords]
  have h1 : (fderiv ℝ exchangeMap (Straightening.join p₀ 0)).det = 1 := by
    rw [hid.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra hle
  obtain ⟨v, hv, hv0⟩ := hconn.intermediate_value hq
    (show Straightening.join p₀ 0 ∈ U by simp [U, p₀]) hcont
    ⟨not_lt.1 hle, h1.symm ▸ zero_le_one⟩
  exact hne v hv hv0

/-- The exchange carries a direction that increases the old function to one that increases the born
one. -/
theorem exists_upward_exchange {q : E4} (h : Cerf.birthFlat q = 0) (hr : q ∉ birthRing) :
    ∃ v, 0 < fderiv ℝ Cerf.birthFlat q v ∧
      0 < fderiv ℝ Cerf.birthHeight (exchangeMap q) (fderiv ℝ exchangeMap q v) := by
  have hp := firstCoord_ne h hr
  set p := firstCoord q with hpdef
  set w := secondCoord q with hwdef
  have hwp : ‖w‖ ^ 2 = sheet p := sheet_eq_of_birthFlat h
  obtain ⟨hm, he⟩ := exchangeScale_spec hp
  have hB : ContDiff ℝ ∞ Cerf.birthFlat := by
    unfold Cerf.birthFlat
    fun_prop
  have hH : ContDiff ℝ ∞ Cerf.birthHeight := by
    have e : Cerf.birthHeight = fun q => planeHeight (firstCoord q) (‖secondCoord q‖ ^ 2) :=
      funext birthHeight_eq
    rw [e]
    exact ContDiff.comp (f := fun q : E4 => (firstCoord q, ‖secondCoord q‖ ^ 2))
      contDiff_planeHeight
      (contDiff_firstCoord.prodMk ((contDiff_norm_sq ℝ).comp contDiff_secondCoord))
  -- reading along a line through the point
  have hkey : ∀ (γ : ℝ → E4) (a : ℝ) (v : E4) (d₁ d₂ : ℝ), γ a = q → HasDerivAt γ v a →
      0 < d₁ → 0 < d₂ → HasDerivAt (Cerf.birthFlat ∘ γ) d₁ a →
      HasDerivAt (fun t => Cerf.birthHeight (exchangeMap (γ t))) d₂ a →
      ∃ v, 0 < fderiv ℝ Cerf.birthFlat q v ∧
        0 < fderiv ℝ Cerf.birthHeight (exchangeMap q) (fderiv ℝ exchangeMap q v) := by
    intro γ a v d₁ d₂ hγ hd h1 h2 hf hg
    refine ⟨v, ?_, ?_⟩
    · have := ((hB.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq a hd
        hγ.symm).unique hf
      rwa [this]
    · have he := ((hH.differentiable (by simp) _).hasFDerivAt.comp q
        ((contDiffAt_exchangeMap hp).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq
        a hd hγ.symm
      have := he.unique hg
      simp only [ContinuousLinearMap.comp_apply] at this
      rwa [this]
  by_cases hw : w = 0
  · -- at the edge the first coordinate rises
    have hs : sheet p = 0 := by rw [← hwp, hw, norm_zero, zero_pow two_ne_zero]
    let γ : ℝ → E4 := fun x => Straightening.join ⟨x, p.im⟩ 0
    have hγ : γ p.re = q := by
      show Straightening.join ⟨p.re, p.im⟩ 0 = q
      rw [Complex.eta, ← hw, hpdef, hwdef, join_coords]
    obtain ⟨d, hd, hE⟩ := exists_hasDerivAt_shift p.re p.im
    have hlt : ∀ᶠ x : ℝ in 𝓝 p.re, sheet ⟨x, p.im⟩ < 1 / 8 :=
      (hasDerivAt_sheet p.re p.im).continuousAt.eventually
        (eventually_lt_nhds (show sheet ⟨p.re, p.im⟩ < 1 / 8 by rw [Complex.eta, hs]; norm_num))
    have hD : (shift p).re = edge p.im 0 := hs ▸ shift_re_eq_edge (p := p) (by rw [hs]; norm_num)
    have hedge := edge_spec p.im (show (0 : ℝ) < 1 / 2 by norm_num)
    have hmono := hasDerivAt_planeHeight_mk (shift p).re p.im 0
    refine hkey γ p.re _ (p.re ^ 2 + 1)
      (((shift p).re ^ 2 + 1 -
          2 * smoothTransition (2 - ((shift p).re ^ 2 + p.im ^ 2 + 0) / 1024) +
        (shift p).re ^ 2 *
          deriv smoothTransition (2 - ((shift p).re ^ 2 + p.im ^ 2 + 0) / 1024) / 256) * d) hγ
      (DifferentiableAt.hasDerivAt (by
        have hl : (fun x : ℝ => (⟨x, p.im⟩ : ℂ)) =
            fun x : ℝ => (x : ℂ) + (p.im : ℂ) * Complex.I :=
          funext fun x => Complex.ext (by simp) (by simp)
        show DifferentiableAt ℝ
          (fun x : ℝ => Straightening.join ((fun x : ℝ => (⟨x, p.im⟩ : ℂ)) x) 0) p.re
        rw [hl]
        exact (contDiff_join.differentiable (by simp) _).comp p.re
          ((Complex.ofRealCLM.differentiableAt.add_const _).prodMk (differentiableAt_const _))))
      (by positivity) (mul_pos ?_ hd) ?_ ?_
    · have h2 := smoothTransition.le_one (2 - ((shift p).re ^ 2 + p.im ^ 2 + 0) / 1024)
      have h3 : 0 ≤ deriv smoothTransition (2 - ((shift p).re ^ 2 + p.im ^ 2 + 0) / 1024) :=
        smoothTransition.monotone.deriv_nonneg
      nlinarith [mul_nonneg (sq_nonneg (shift p).re) h3, one_lt_pow₀ (hD ▸ hedge.1) two_ne_zero]
    · refine ((((hasDerivAt_id' p.re).pow 3).div_const 3).add (hasDerivAt_id' p.re)
        |>.sub_const (p.im ^ 2)).congr_of_eventuallyEq (.of_forall fun x => ?_) |>.congr_deriv
          (by simp)
      simp [γ, birthFlat_join]
    · have hc := hmono.comp_of_eq p.re hE (by rw [Complex.eta])
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [hlt] with x hx
      obtain ⟨-, hsh⟩ := exchangePlane_eq_shift hx.le
      show Cerf.birthHeight (exchangeMap (Straightening.join ⟨x, p.im⟩ 0)) = _
      rw [exchangeMap, firstCoord_join, secondCoord_join, smul_zero, birthHeight_join, norm_zero,
        zero_pow two_ne_zero, hsh]
      exact congrArg (planeHeight · 0) (Complex.ext rfl rfl)
  · -- elsewhere the second coordinate lengthens
    let γ : ℝ → E4 := fun t => Straightening.join p (t • w)
    have hγ : γ 1 = q := by simp [γ, p, w]
    have hw2 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
    have hpos := deriv_planeHeight_pos (p := exchangePlane p) (Q := exchangeScale p * sheet p)
      (mul_nonneg hm.le (hwp ▸ hw2.le))
    refine hkey γ 1 _ (2 * ‖w‖ ^ 2)
      ((1 + (exchangePlane p).re *
        deriv smoothTransition
          (2 - (‖exchangePlane p‖ ^ 2 + exchangeScale p * sheet p) / 1024) / 512) *
        (2 * (exchangeScale p * ‖w‖ ^ 2))) hγ
      (DifferentiableAt.hasDerivAt ((contDiff_join.differentiable (by simp) _).comp (1 : ℝ)
        ((differentiableAt_const p).prodMk (differentiableAt_id.smul_const w))))
      (by positivity) (mul_pos hpos (by positivity)) ?_ ?_
    · refine ((((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (‖w‖ ^ 2)).const_add
        (p.re ^ 3 / 3 + p.re - p.im ^ 2)).congr_of_eventuallyEq (.of_forall fun t => ?_)
          |>.congr_deriv (by simp)
      simp [γ, birthFlat_join, mul_pow]
    · have hl : HasDerivAt (fun t : ℝ => exchangeScale p * (t ^ 2 * ‖w‖ ^ 2))
          (2 * (exchangeScale p * ‖w‖ ^ 2)) 1 :=
        ((((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (‖w‖ ^ 2)).const_mul _).congr_deriv
          (by simp; ring)
      refine ((hasDerivAt_planeHeight (exchangePlane p) _).comp_of_eq (1 : ℝ) hl
        (by rw [hwp]; ring)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      show Cerf.birthHeight (exchangeMap (Straightening.join p (t • w))) = _
      rw [exchangeMap, firstCoord_join, secondCoord_join, birthHeight_join]
      simp [mul_pow, sq_sqrt hm.le]

end HandleCalculus

end
