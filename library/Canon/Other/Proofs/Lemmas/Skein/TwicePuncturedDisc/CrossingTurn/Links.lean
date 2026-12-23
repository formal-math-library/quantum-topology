import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CrossingTurn.Stages
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.FigureEightResolution

/-!
# The class of the turned crossing

The turned crossing deforms to the raised crossing with the framing turned once at each strand, so
its class is `A⁶` times that of the figure eight with the raised crossing.

## Main results

* `Canon.Skein.TwicePuncturedDisc.CrossingTurn.isDiscSpaceLink_stage`
* `Canon.Skein.TwicePuncturedDisc.CrossingTurn.mk_turnedLink`
-/

noncomputable section

open Real Set Module
open scoped ContDiff Manifold

namespace Canon.Skein.TwicePuncturedDisc.CrossingTurn

open Closure
open Skein.Torus (toHeight coe_toHeight toHeight_coe)
open LineKink (oneTurn contDiff_oneTurn oneTurn_of_le oneTurn_of_ge)

variable {across : Bool} {k : ℝ}

/-- The speed of the figure eight along the strands. -/
def alongSpeed (across : Bool) (t : ℝ) : ℝ :=
  if across then 4 * π * (cn t ^ 2 - sn t ^ 2) else -(6 * π * cn t)

lemma alongOf_deriv {γ : ℝ → (ℝ × ℝ) × ℝ} {d : (ℝ × ℝ) × ℝ} {t : ℝ} (hd : HasDerivAt γ d t)
    (h : ∀ x, alongOf across (γ x).1 = along across (sn x) (cn x)) :
    alongOf across d.1 = alongSpeed across t := by
  have h1 : HasDerivAt (fun x => (γ x).1) d.1 t :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have he := hasDerivAt_eight t
  cases across
  · have h2 : HasDerivAt (fun x => (γ x).1.1) d.1.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : (fun x => (γ x).1.1) = fun x => (eightPoint x).1 := funext fun x => by
      have := (h x).trans (alongOf_eight x).symm
      simpa [alongOf] using this
    rw [h3] at h2
    have := h2.unique ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he)
    simp [alongOf, alongSpeed, this]
  · have h2 : HasDerivAt (fun x => (γ x).1.2) d.1.2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : (fun x => (γ x).1.2) = fun x => (eightPoint x).2 := funext fun x => by
      have := (h x).trans (alongOf_eight x).symm
      simpa [alongOf] using this
    rw [h3] at h2
    have := h2.unique ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he)
    simp [alongOf, alongSpeed, this]

lemma alongSpeed_ne_zero {t : ℝ} (h : sn t ^ 2 ≤ 1 / 4) : alongSpeed across t ≠ 0 := by
  have hcs := sn_sq_add_cn_sq t
  have hπ := pi_pos
  cases across <;> simp only [alongSpeed, Bool.false_eq_true, if_false, if_true]
  · intro h0
    have : cn t = 0 := by simpa [hπ.ne'] using h0
    rw [this] at hcs; linarith
  · exact mul_ne_zero (by positivity) (by linarith)

lemma stagePoint_mem (hk : k ∈ Icc (1 / 4 : ℝ) 1) (u t : ℝ) :
    stagePoint across k u t ∈ discRegion := by
  have hk0 : 0 < k := by linarith [hk.1]
  rcases le_or_gt (10000 * sn t ^ 2) 4 with hS | hS
  · have h := stage_sq_le (across := across) hk u hS
    have hcs := sn_sq_add_cn_sq t
    set X := stageOffset across k u (sn t) (cn t) with hX
    set Z := stageExcess across k u (sn t) (cn t) with hZ
    have hX2 : X ^ 2 ≤ 1 / 225 := by nlinarith [sq_nonneg Z]
    have hZ2 : (Z / k) ^ 2 ≤ 1 / 9 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg X, hk.1]
    have hv : (stagePoint across k u t).1 =
        if across then (X, 2 * sn t * cn t) else (3 * sn t, X) := by
      cases across <;> simp [stagePoint, axisVector, offset, eightPoint_eq, ← hX]
    refine ⟨mem_twicePuncturedDisc.2 ?_, ?_, ?_⟩
    · rw [hv]
      have hC : cn t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sn t)]
      cases across <;> simp only [Bool.false_eq_true, if_false, if_true]
      · refine ⟨by nlinarith, fun e => ?_, fun e => ?_⟩ <;>
          rw [Prod.mk.injEq] at e <;> nlinarith [e.1]
      · refine ⟨by nlinarith, fun e => ?_, fun e => ?_⟩ <;>
          rw [Prod.mk.injEq] at e <;> nlinarith [e.1]
    all_goals
      show _ < _
      rw [stagePoint]
      obtain ⟨h1, h2⟩ := abs_le.1 ((sqrt_sq_eq_abs _).symm.trans_le
        ((sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 3)).2 (hZ2.trans (by norm_num))))
      simp only [← hZ]
      linarith
  · obtain ⟨e1, e2, -⟩ := outside_box (across := across) (k := k) (u := u) (C := cn t) hS.le
    simp only [stagePoint, e1, e2, sub_self, zero_smul, add_zero, zero_div]
    exact ⟨eightPoint_mem t, by norm_num⟩

lemma turnFrame_ne_zero (hk : k ≠ 0) (t : ℝ) :
    alongOf across (turnedFrame across k t).1 = 0 ∧ turnedFrame across k t ≠ 0 := by
  refine ⟨by cases across <;> simp [turnedFrame, alongOf, axisVector], fun h => ?_⟩
  have h1 : k * turnSin across (sn t) (cn t) = 0 ∧ turnCos across (sn t) (cn t) = 0 := by
    cases across <;> simpa [turnedFrame, axisVector, Prod.ext_iff] using h
  rcases le_or_gt (10000 * sn t ^ 2) 4 with hS | hS
  · obtain ⟨-, e2, e3⟩ :=
      inside_box (across := across) (k := k) (u := 1) (sn_sq_add_cn_sq t) hS
    have h2 := (mul_eq_zero.1 h1.1).resolve_left hk
    rw [e3] at h2
    rw [e2] at h1
    have := sin_sq_add_cos_sq (turnOf across (along across (sn t) (cn t)))
    rw [h2, h1.2] at this
    norm_num at this
  · rw [(outside_box (across := across) (k := k) (u := 1) (C := cn t) hS.le).2.2.2.1] at h1
    exact one_ne_zero h1.2

lemma deriv_eight_ne_zero (t : ℝ) :
    ((6 * π * cn t, 4 * π * (cn t ^ 2 - sn t ^ 2)) : ℝ × ℝ) ≠ 0 := by
  intro h
  have hcs := sn_sq_add_cn_sq t
  simp only [Prod.mk_eq_zero, mul_eq_zero, pi_ne_zero] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2 hcs
  nlinarith [h2]

lemma contDiff_turnedFrame : ContDiff ℝ ∞ (turnedFrame across k) := by
  have hσ : ContDiff ℝ ∞ fun t => turnOf across (along across (sn t) (cn t)) :=
    contDiff_turnOf.comp (by
      have := contDiff_sn; have := contDiff_cn
      cases across <;> simp only [along] <;> simp <;> fun_prop)
  have hbox : ContDiff ℝ ∞ fun t => boxCut (sn t) :=
    contDiff_const.sub (smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_sn.pow 2)).sub contDiff_const).div_const 3))
  have h1 : ContDiff ℝ ∞ fun t => k * turnSin across (sn t) (cn t) :=
    contDiff_const.mul (hbox.mul hσ.sin)
  have h2 : ContDiff ℝ ∞ fun t => turnCos across (sn t) (cn t) :=
    contDiff_const.add (hbox.mul (hσ.cos.sub contDiff_const))
  exact (h1.smul contDiff_const).prodMk h2

/-- Away from the crossing the turned crossing follows the figure eight. -/
lemma deriv_stagePoint_far {u t : ℝ} {d : (ℝ × ℝ) × ℝ} (hd : HasDerivAt (stagePoint across k u) d t)
    (hS : 1 / 2500 < sn t ^ 2) : d.1 = (6 * π * cn t, 4 * π * (cn t ^ 2 - sn t ^ 2)) := by
  have hev : (fun x => (stagePoint across k u x).1) =ᶠ[nhds t] eightPoint := by
    filter_upwards [((contDiff_sn.continuous.pow 2).tendsto t).eventually_const_lt hS] with x hx
    have h4 : 4 ≤ 10000 * sn x ^ 2 := by simp only [Pi.pow_apply] at hx; linarith
    simp only [stagePoint, (outside_box (across := across) (k := k) (u := u) (C := cn x) h4).1,
      sub_self, zero_smul, add_zero]
  have h1 : HasDerivAt (fun x => (stagePoint across k u x).1) d.1 t :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t hd
  exact (h1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_eight t)

lemma independent_stage (hk : k ≠ 0) {u t : ℝ} {d : (ℝ × ℝ) × ℝ}
    (hd : HasDerivAt (stagePoint across k u) d t) :
    LinearIndependent ℝ ![d, turnedFrame across k t] := by
  obtain ⟨hF1, hF2⟩ := turnFrame_ne_zero (across := across) hk t
  rw [LinearIndependent.pair_iff]
  intro a b hab
  suffices a = 0 by
    subst this
    simp only [zero_smul, zero_add, smul_eq_zero] at hab
    exact ⟨rfl, hab.resolve_right hF2⟩
  rcases le_or_gt (sn t ^ 2) (1 / 4) with hS | hS
  · have h1 : alongOf across (a • d + b • turnedFrame across k t).1 =
        a * alongOf across d.1 + b * alongOf across (turnedFrame across k t).1 := by
      cases across <;> simp [alongOf]
      ring
    have h0 : alongOf across ((0 : (ℝ × ℝ) × ℝ)).1 = 0 := by cases across <;> simp [alongOf]
    rw [hab, hF1, alongOf_deriv hd fun x => (offsetOf_stagePoint u x).2, h0, mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (alongSpeed_ne_zero hS)
  · obtain ⟨-, -, -, e4, e5⟩ := outside_box (across := across) (k := k) (u := u) (C := cn t)
      (show 4 ≤ 10000 * sn t ^ 2 by linarith)
    have h2 := congrArg Prod.fst hab
    simp only [Prod.fst_add, Prod.smul_fst, turnedFrame, e5, mul_zero, zero_smul, smul_zero,
      add_zero, Prod.fst_zero, deriv_stagePoint_far hd (by linarith)] at h2
    exact (smul_eq_zero.1 h2).resolve_right (deriv_eight_ne_zero t)

variable (across) in
/-- At every stage the turned crossing is a framed knot. -/
lemma isDiscSpaceLink_stage (hk : k ∈ Icc (1 / 4 : ℝ) 1) (u : ℝ) :
    IsDiscSpaceLink (fun _ : Fin 1 => stagePoint across k u) fun _ => turnedFrame across k := by
  have hk0 : 0 < k := by linarith [hk.1]
  have hs : ContDiff ℝ ∞ (stagePoint across k u) :=
    (contDiff_stagePoint hk0).comp (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id)
  refine ⟨fun _ => hs, fun _ => contDiff_turnedFrame, fun _ => stagePoint_mem hk u,
    fun _ t => ?_, fun _ t => ?_,
    fun i j s t e => ⟨Subsingleton.elim i j, stagePoint_injective hk e⟩,
    fun _ t => independent_stage hk0.ne' (hs.differentiable (by simp) t).hasDerivAt⟩
  · simp [stagePoint, sn_add_one, cn_add_one, eightPoint_eq]
  · simp [turnedFrame, sn_add_one, cn_add_one]

variable (across) in
/-- The link at stage `u` of the turned crossing. -/
def stageLink (hk : k ∈ Icc (1 / 4 : ℝ) 1) (u : ℝ) :
    FramedLink discModel (twicePuncturedDisc × openUnitInterval) :=
  (isDiscSpaceLink_stage across hk u).link

lemma isIsotopic_stageLink (hk : k ∈ Icc (1 / 4 : ℝ) 1) :
    (stageLink across hk 0).IsIsotopic (stageLink across hk 1) :=
  (isDiscSpaceLink_stage across hk 0).isIsotopic (isDiscSpaceLink_stage across hk 1)
    (fun _ p => stagePoint across k p.1 p.2) (fun _ p => turnedFrame across k p.2)
    (fun _ => contDiff_stagePoint (by linarith [hk.1]))
    (fun _ => ((isDiscSpaceLink_stage across hk 0).smooth_framing 0).comp contDiff_snd)
    (fun u _ => isDiscSpaceLink_stage across hk u) (fun _ _ => ⟨rfl, rfl⟩) fun _ _ => ⟨rfl, rfl⟩

/-! ### The flat figure eights -/

/-- The height of the figure eight that is flat away from the crossing. -/
def flatHeight (c : ℝ) (t : ℝ) : ℝ := 1 / 2 + excess c (sn t) (cn t)

lemma abs_excess_le {c : ℝ} (hc : |c| = 1) (t : ℝ) : |excess c (sn t) (cn t)| ≤ 1 / 50 := by
  have hC : |cn t| ≤ 1 := abs_cos_le_one _
  rw [excess, abs_div, abs_mul, abs_mul, hc, one_mul, abs_of_nonneg (rise_mem _).1,
    abs_of_pos (by norm_num : (0 : ℝ) < 50)]
  gcongr
  exact mul_le_one₀ (rise_mem _).2 (abs_nonneg _) hC

/-- The figure eights whose heights differ from one half only at the crossing. -/
lemma isDiscLink_flat {c : ℝ} (hc : |c| = 1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    IsDiscLink (fun _ : Fin 1 => eightPoint) fun _ t =>
      1 / 2 + (1 - v) * (c / 4 * cn t) + v * excess c (sn t) (cn t) := by
  refine ⟨fun _ => by unfold eightPoint; fun_prop, fun _ => ?_, fun _ => eightPoint_mem,
    fun _ t => ?_, fun _ t => ?_, fun _ t => ?_, fun i j s t e1 e2 => ?_, fun _ t => ?_⟩
  · have := contDiff_sn; have := contDiff_cn
    have : ContDiff ℝ ∞ fun t => rise (sn t) :=
      contDiff_const.sub (smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_sn.pow 2)))
    unfold excess; fun_prop
  · have h1 : |c / 4 * cn t| ≤ 1 / 4 := by
      rw [abs_mul, abs_div, hc]
      norm_num
      exact abs_cos_le_one _
    have h2 := abs_excess_le hc t
    rw [abs_le] at h1 h2
    obtain ⟨hv0, hv1⟩ := hv
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 (sub_nonneg.2 hv1),
      mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.2 hv1), mul_le_mul_of_nonneg_left h2.1 hv0,
      mul_le_mul_of_nonneg_left h2.2 hv0]
  · simp [eightPoint_eq, sn_add_one, cn_add_one]
  · simp [sn_add_one, cn_add_one]
  · refine ⟨Subsingleton.elim i j, ?_⟩
    simp only [eightPoint_eq, Prod.mk.injEq] at e1
    have hs : sn s = sn t := by linarith [e1.1]
    refine exists_eq_add_int hs ?_
    rcases eq_or_ne (sn s) 0 with h0 | h0
    · rw [← hs, h0, excess, excess, rise_zero] at e2
      have hc0 : c ≠ 0 := fun h => by simp [h] at hc
      refine mul_left_cancel₀ (mul_ne_zero hc0 (show (1 - v) / 4 + v / 50 ≠ 0 from
        ne_of_gt ?_)) (by linarith)
      obtain ⟨hv0, hv1⟩ := hv
      linarith
    · exact mul_left_cancel₀ h0 (by rw [← hs] at e1; linarith [e1.2])
  · rw [(hasDerivAt_eight t).deriv]
    exact deriv_eight_ne_zero t

/-- The flat figure eight with crossing of sign `c`, framed vertically. -/
def flatEight {c : ℝ} (hc : |c| = 1) :
    FramedLink discModel (twicePuncturedDisc × openUnitInterval) :=
  discLink 1 one_ne_zero (isDiscLink_flat hc unitInterval.one_mem)

lemma band_flatEight {c : ℝ} (hc : |c| = 1) (i : Fin (flatEight hc).numComponents) (t : ℝ) :
    (flatEight hc).band i t = spaceFramed (eightPoint t, flatHeight c t) ((0, 0), 1) := by
  have h := (isDiscLink_flat hc unitInterval.one_mem).height_mem 0 t
  simp only [sub_self, zero_mul, add_zero, one_mul] at h
  rw [show (((0, 0), 1) : (ℝ × ℝ) × ℝ) = (0, 1) from rfl,
    spaceFramed_vertical (p := (eightPoint t, flatHeight c t)) ⟨eightPoint_mem t, h⟩]
  show discPoint 1 (eightPoint t) _ = _
  simp [flatHeight]

lemma isIsotopic_flatEight {c : ℝ} (hc : |c| = 1) (hc4 : |c / 4| ≤ 1 / 4) (hc8 : 1 / 8 < |c / 4|) :
    (eightKnot (c / 4) hc4 hc8).IsIsotopic (flatEight hc) := by
  refine .trans _ (discLink 1 one_ne_zero (isDiscLink_flat hc unitInterval.zero_mem)) _
    (FramedLink.isIsotopic_of_support_eq ?_) ?_
  · have h : ∀ t, discPoint 1 (eightPoint t)
        (1 / 2 + (1 - 0) * (c / 4 * cn t) + 0 * excess c (sn t) (cn t)) =
          bandLongitude discModel (eightBand (c / 4) hc4) 0 t := fun t => by
      refine Bundle.TotalSpace.ext (Prod.ext ?_ ?_)
        (heq_of_eq (mfderiv_eightBand_vertical _ _ t).symm)
      · exact Subtype.ext (coe_toDisc (eightPoint_mem t))
      · refine Subtype.ext ((coe_toHeight
          ((isDiscLink_flat hc unitInterval.zero_mem).height_mem 0 t)).trans ?_)
        show _ = eightHeight (c / 4) (t, 0)
        simp [eightHeight, cn]
    rw [support_discLink]
    ext x
    simp only [FramedLink.support, eightKnot, IsSmoothBand.longitudes, mem_iUnion, mem_range, h]
  · refine isIsotopic_discLink (fun _ => 1) (fun _ p => eightPoint p.2)
      (fun _ p => 1 / 2 + (1 - p.1) * (c / 4 * cn p.2) + p.1 * excess c (sn p.2) (cn p.2))
      contDiff_const (fun _ => by unfold eightPoint; fun_prop) (fun _ => ?_)
      (fun _ _ => one_ne_zero) (fun u hu => isDiscLink_flat hc hu)
      ⟨rfl, fun _ t => ⟨rfl, rfl⟩⟩ ⟨rfl, fun _ t => ⟨rfl, rfl⟩⟩
    have := contDiff_sn; have := contDiff_cn
    have : ContDiff ℝ ∞ fun p : ℝ × ℝ => rise (sn p.2) :=
      contDiff_const.sub (smoothTransition.contDiff.comp
        (contDiff_const.mul ((contDiff_sn.comp contDiff_snd).pow 2)))
    unfold excess; fun_prop

end Canon.Skein.TwicePuncturedDisc.CrossingTurn

end
