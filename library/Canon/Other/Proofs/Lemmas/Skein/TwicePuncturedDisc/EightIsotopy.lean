import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.FigureEightResolution
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.PlumbingMap
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceCriteria
import Canon.Other.Proofs.Lemmas.Skein.Torus.SlidDiagonal

/-!
# The plumbed diagonal that is a figure eight

The plumbing takes the slid diagonal of slope `-1` to a curve over
`(48 cos τ, -36 sin τ cos τ) / (16 + 9 sin² τ)` framed by the normal of the surface. Turning the
framing upright and straightening the curve gives a figure eight.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- The curve at stage `v` of the straightening. -/
def eightShape (a v t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((48 * cos (2 * π * t) / (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2),
    -((36 - 4 * v) * (sin (2 * π * t) * cos (2 * π * t))) /
      (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2)),
    1 / 2 + 40 * a * sin (2 * π * t) / (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2))

/-- The normal of the surface along the plumbed diagonal. -/
def eightNormal (a t : ℝ) : (ℝ × ℝ) × ℝ :=
  (16 + 9 * sin (2 * π * t) ^ 2)⁻¹ •
    ((2 * a * (25 * sin (2 * π * t) ^ 2 - 16), 24 * a * sin (2 * π * t)),
      -(60 * (sin (2 * π * t) * cos (2 * π * t))))

/-- The smooth step from `0` to `1` stays between them. -/
lemma smoothTransition_mem (v : ℝ) : smoothTransition v ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg v, smoothTransition.le_one v⟩

lemma eightDenom_pos {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < 16 + 9 * (1 - v) * sin (2 * π * t) ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (sq_nonneg (sin (2 * π * t)))]

lemma contDiff_eightShape (a : ℝ) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hm : ∀ p, v p ∈ Icc (0 : ℝ) 1) : ContDiff ℝ ∞ fun p : ℝ × ℝ => eightShape a (v p) p.2 := by
  have hd : ∀ p : ℝ × ℝ, 16 + 9 * (1 - v p) * sin (2 * π * p.2) ^ 2 ≠ 0 :=
    fun p => (eightDenom_pos (hm p) p.2).ne'
  unfold eightShape
  fun_prop (disch := exact hd)

lemma contDiff_eightNormal (a : ℝ) : ContDiff ℝ ∞ (eightNormal a) := by
  have hd : ∀ t : ℝ, 16 + 9 * sin (2 * π * t) ^ 2 ≠ 0 := fun t => by positivity
  unfold eightNormal
  fun_prop (disch := exact hd)

lemma contDiff_eightShape_stage (a : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (eightShape a v) := by
  have hd : ∀ t : ℝ, 16 + 9 * (1 - v) * sin (2 * π * t) ^ 2 ≠ 0 :=
    fun t => (eightDenom_pos hv t).ne'
  unfold eightShape
  fun_prop (disch := exact hd)

lemma eightShape_mem {a v : ℝ} (ha : a ^ 2 = 1 / 100) (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    eightShape a v t ∈ discRegion := by
  have hd := eightDenom_pos hv t
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  unfold eightShape
  set C := cos (2 * π * t)
  set S := sin (2 * π * t)
  set D := 16 + 9 * (1 - v) * S ^ 2 with hD
  have hD16 : 16 ≤ D := by nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (sq_nonneg S)]
  have hh : |40 * a * S / D| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, ← sqrt_sq_eq_abs, sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, ha]
    nlinarith [sq_nonneg C]
  rw [abs_le] at hh
  refine ⟨mem_twicePuncturedDisc.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show (48 * C / D) ^ 2 + (-((36 - 4 * v) * (S * C)) / D) ^ 2 < 16
    rw [div_pow, div_pow, ← add_div, div_lt_iff₀ (by positivity)]
    have h1 : (36 - 4 * v) ^ 2 ≤ 36 ^ 2 := by nlinarith [hv.1, hv.2]
    have h2 : (S * C) ^ 2 ≤ C ^ 2 := by nlinarith [sq_nonneg (C * C)]
    have h3 : 0 ≤ (S * C) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul h1 h2 h3 (by norm_num), mul_self_le_mul_self (by norm_num) hD16]
  iterate 2
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy⟩ := h
    rw [div_eq_iff hd.ne'] at hx hy
    have hne : (36 - 4 * v) ≠ 0 := by linarith [hv.2]
    rcases mul_eq_zero.1 (show S * C = 0 from
      (mul_eq_zero.1 (show (36 - 4 * v) * (S * C) = 0 by linarith)).resolve_left hne) with h0 | h0
    · have hC : C ^ 2 = 1 := by rw [h0] at hcs; linarith
      rw [hD, h0] at hx
      rcases sq_eq_one_iff.1 hC with e | e <;> rw [e] at hx <;> norm_num at hx
    · rw [h0] at hx
      linarith
  all_goals
    show _ < _
    linarith

lemma periodic_eightShape (a v t : ℝ) : eightShape a v (t + 1) = eightShape a v t := by
  simp only [eightShape, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]

lemma periodic_eightNormal (a t : ℝ) : eightNormal a (t + 1) = eightNormal a t := by
  simp only [eightNormal, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]

lemma eightShape_injective {a v : ℝ} (ha : a ≠ 0) (hv : v ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : eightShape a v s = eightShape a v t) : ∃ k : ℤ, t = s + k := by
  have hs := eightDenom_pos hv s
  have ht := eightDenom_pos hv t
  have e1 := sin_sq_add_cos_sq (2 * π * s)
  have e2 := sin_sq_add_cos_sq (2 * π * t)
  simp only [eightShape, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨⟨hx, -⟩, hh⟩ := h
  rw [div_eq_div_iff hs.ne' ht.ne'] at hx hh
  set Ds := 16 + 9 * (1 - v) * sin (2 * π * s) ^ 2
  set Dt := 16 + 9 * (1 - v) * sin (2 * π * t) ^ 2
  have hx' : cos (2 * π * s) * Dt = cos (2 * π * t) * Ds := by linarith
  have hh' : sin (2 * π * s) * Dt = sin (2 * π * t) * Ds :=
    mul_left_cancel₀ (show 40 * a ≠ 0 by simp [ha]) (by linear_combination hh)
  have hD : Dt = Ds := by
    refine (sq_eq_sq₀ ht.le hs.le).1 ?_
    linear_combination (cos (2 * π * s) * Dt + cos (2 * π * t) * Ds) * hx' +
      (sin (2 * π * s) * Dt + sin (2 * π * t) * Ds) * hh' - Dt ^ 2 * e1 + Ds ^ 2 * e2
  rw [hD] at hx' hh'
  exact exists_int_of_cos_sin (mul_right_cancel₀ hs.ne' hx') (mul_right_cancel₀ hs.ne' hh')

/-- The velocity of the plumbed eight at stage `v`. -/
lemma hasDerivAt_eightShape (a : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ∃ z : ℝ, HasDerivAt (eightShape a v)
      ((-(96 * π) * sin (2 * π * t) *
          (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2 + 18 * (1 - v) * cos (2 * π * t) ^ 2) /
            (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2) ^ 2,
        -(2 * π * (36 - 4 * v)) *
          ((cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2) *
              (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2) -
            18 * (1 - v) * sin (2 * π * t) ^ 2 * cos (2 * π * t) ^ 2) /
            (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2) ^ 2), z) t := by
  have hne := (eightDenom_pos hv t).ne'
  have hC := hasDerivAt_cos_two_pi_mul t
  have hS := hasDerivAt_sin_two_pi_mul t
  have hD : HasDerivAt (fun t => 16 + 9 * (1 - v) * sin (2 * π * t) ^ 2) _ t :=
    ((hS.fun_pow 2).const_mul (9 * (1 - v))).const_add 16
  refine ⟨_, HasDerivAt.prodMk (HasDerivAt.prodMk (((hC.const_mul 48).div hD hne).congr_deriv ?_)
    ((((hS.fun_mul hC).const_mul (36 - 4 * v)).fun_neg.div hD hne).congr_deriv ?_))
    ((((hS.const_mul (40 * a)).div hD hne)).const_add (1 / 2))⟩
  all_goals
    push_cast
    field_simp
    ring

lemma eightShape_deriv_ne_zero (a : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (deriv (eightShape a v) t).1 ≠ 0 := by
  obtain ⟨z, hz⟩ := hasDerivAt_eightShape a hv t
  rw [hz.deriv]
  intro h
  have hd := eightDenom_pos hv t
  have hpos : 0 < 16 + 9 * (1 - v) * sin (2 * π * t) ^ 2 + 18 * (1 - v) * cos (2 * π * t) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (sq_nonneg (cos (2 * π * t)))]
  simp only [Prod.mk_eq_zero, div_eq_zero_iff, pow_eq_zero_iff, hd.ne', or_false,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hS : sin (2 * π * t) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hpos.ne')).resolve_left
      (neg_ne_zero.2 (by positivity))
  have hC : cos (2 * π * t) ^ 2 = 1 :=
      by linarith [sin_sq_add_cos_sq (2 * π * t), hS ▸ (rfl : (0 : ℝ) = 0), show sin (2 * π * t) ^ 2
           = 0 by rw [hS]; ring]
  have hne : -(2 * π * (36 - 4 * v)) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero two_pi_pos.ne' (by linarith [hv.2]))
  have := (mul_eq_zero.1 h2).resolve_left hne
  rw [hS, hC] at this
  norm_num at this

/-- With the framing part of the way from the normal to the vertical the plumbed eight is a
link. -/
lemma isDiscSpaceLink_eightTurn {a d v : ℝ} (ha : a ^ 2 = 1 / 100) (hd : d ≠ 0)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    IsDiscSpaceLink (n := 1) (fun _ => eightShape a 0)
      fun _ t => ((1 - v) * d) • eightNormal a t + v • ((0 : ℝ × ℝ), (1 : ℝ)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; norm_num at ha
  refine ⟨fun _ => contDiff_eightShape_stage a h0,
    fun _ => ((contDiff_eightNormal a).const_smul _).add contDiff_const,
    fun _ t => eightShape_mem ha h0 t, fun _ t => periodic_eightShape a 0 t,
    fun _ t => by simp [periodic_eightNormal],
    fun i j s t h => ⟨Subsingleton.elim i j, eightShape_injective ha0 h0 h⟩, fun _ t => ?_⟩
  refine independent_of_cross (eightShape_deriv_ne_zero a h0 t) ?_
  obtain ⟨z, hz⟩ := hasDerivAt_eightShape a h0 t
  rw [hz.deriv]
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · exact .inr ⟨by simp, by simp⟩
  left
  have e := sin_sq_add_cos_sq (2 * π * t)
  set C := cos (2 * π * t)
  set S := sin (2 * π * t)
  have hden : 0 < 16 + 9 * S ^ 2 := by positivity
  have hneg : -256 + 512 * S ^ 2 - 881 * (S ^ 2) ^ 2 < 0 := by
    nlinarith [sq_nonneg (S ^ 2 - 256 / 881)]
  have key : (1 - v) * d * (2 * π) * 72 * a * (-256 + 512 * S ^ 2 - 881 * (S ^ 2) ^ 2) /
      (16 + 9 * S ^ 2) ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_pos.2 hv1).ne' hd) two_pi_pos.ne') (by norm_num)) ha0) hneg.ne) (by positivity)
  refine fun h => key (Eq.trans ?_ h)
  simp only [eightNormal, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
    smul_zero, add_zero]
  have hC : C ^ 2 = 1 - S ^ 2 := by linarith
  simp only [hC]
  field_simp
  ring

lemma isDiscSpaceLink_eightShape {a v : ℝ} (ha : a ^ 2 = 1 / 100) (hv : v ∈ Icc (0 : ℝ) 1) :
    IsDiscSpaceLink (n := 1) (fun _ => eightShape a v) fun _ _ => ((0 : ℝ × ℝ), (1 : ℝ)) := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; norm_num at ha
  exact ⟨fun _ => contDiff_eightShape_stage a hv,
    fun _ => contDiff_const, fun _ t => eightShape_mem ha hv t,
    fun _ t => periodic_eightShape a v t, fun _ _ => rfl,
    fun i j s t h => ⟨Subsingleton.elim i j, eightShape_injective ha0 hv h⟩,
    fun _ t => independent_of_cross (eightShape_deriv_ne_zero a hv t) (.inr ⟨rfl, one_ne_zero⟩)⟩

/-- The plumbed diagonal of slope `-1` in space coordinates. -/
lemma plumbAngle_slid_neg_one (a d t : ℝ) :
    plumbAngle a d (slidDiagonal (-1) (1 / 3) t, 1 / 2) = eightShape a 0 t ∧
      plumbNormalAngle a (slidDiagonal (-1) (1 / 3) t) = eightNormal a t := by
  have hu : |(1 / 3 : ℝ)| < 1 := by norm_num
  have e := sin_sq_add_cos_sq (2 * π * t)
  have h1 := slide_denom_pos hu (2 * π * t)
  have h2 := slide_denom_pos hu (π + -1 * (2 * π * t))
  have hc : cos (π + -1 * (2 * π * t)) = -cos
      (2 * π * t) := by rw [neg_one_mul, ← sub_eq_add_neg, cos_pi_sub]
  have hs : sin (π + -1 * (2 * π * t)) = sin
      (2 * π * t) := by rw [neg_one_mul, ← sub_eq_add_neg, sin_pi_sub]
  rw [hc] at h2
  set C := cos (2 * π * t) with hC
  set S := sin (2 * π * t) with hS
  have hp : 0 < 5 + 3 * C := by linarith [neg_one_le_cos (2 * π * t)]
  have hm : 0 < 5 - 3 * C := by linarith [cos_le_one (2 * π * t)]
  have hprod : (16 : ℝ) + 9 * S ^ 2 = (5 + 3 * C) * (5 - 3 * C) := by linear_combination 9 * e
  have k1 : cos (slide (1 / 3) (2 * π * t)) = (5 * C + 3) / (5 + 3 * C) := by
    rw [cos_slide hu, ← hC, div_eq_div_iff h1.ne' hp.ne']; ring
  have k2 : sin (slide (1 / 3) (2 * π * t)) = 4 * S / (5 + 3 * C) := by
    rw [sin_slide hu, ← hC, ← hS, div_eq_div_iff h1.ne' hp.ne']; ring
  have k3 : cos (slide (1 / 3) (π + -1 * (2 * π * t))) = (3 - 5 * C) / (5 - 3 * C) := by
    rw [cos_slide hu, hc, div_eq_div_iff h2.ne' hm.ne']; ring
  have k4 : sin (slide (1 / 3) (π + -1 * (2 * π * t))) = 4 * S / (5 - 3 * C) := by
    rw [sin_slide hu, hc, hs, div_eq_div_iff h2.ne' hm.ne']; ring
  simp only [plumbAngle, plumbSurfaceAngle, plumbNormalAngle, slidDiagonal, k1, k2, k3, k4,
    sub_self, mul_zero, zero_smul, add_zero, plumbSurface, plumbNormal, eightShape, eightNormal,
    sub_zero, mul_one, ← hC, ← hS, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, hprod]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> field_simp
  all_goals
    first
      | ring1
      | linear_combination (-25 * a * (25 - C ^ 2 * 9)⁻¹) * e

/-- The stage with vertical framing at `v = 1` is one of the two figure eights. -/
lemma isIsotopic_eightShape_one {a c : ℝ} (hac : c = -5 / 2 * a) (hc : |c| ≤ 1 / 4)
    (hc' : 1 / 8 < |c|) (h : IsDiscSpaceLink (n := 1) (fun _ => eightShape a 1)
      fun _ _ => ((0 : ℝ × ℝ), (1 : ℝ))) :
    h.link.IsIsotopic (eightKnot c hc hc') := by
  refine FramedLink.isIsotopic_of_support_eq ?_
  have key : ∀ t, spaceFramed (eightShape a 1 t) ((0 : ℝ × ℝ), (1 : ℝ)) =
      bandLongitude discModel (eightBand c hc) 0 (t + 1 / 4) := fun t => by
    rw [spaceFramed_vertical (h.mem 0 t)]
    have hc1 : cos (2 * π * (t + 1 / 4)) = -sin (2 * π * t) := by
      rw [show 2 * π * (t + 1 / 4) = 2 * π * t + π / 2 by ring, cos_add_pi_div_two]
    have hs1 : sin (2 * π * (t + 1 / 4)) = cos (2 * π * t) := by
      rw [show 2 * π * (t + 1 / 4) = 2 * π * t + π / 2 by ring, sin_add_pi_div_two]
    refine Bundle.TotalSpace.ext (Prod.ext ?_ ?_)
      (heq_of_eq (mfderiv_eightBand_vertical c hc (t + 1 / 4)).symm)
    · refine Subtype.ext ((coe_toDisc (h.mem 0 t).1).trans ?_)
      show (eightShape a 1 t).1 = eightPoint (t + 1 / 4)
      simp only [eightShape, eightPoint, sin_two_mul, hc1, hs1]
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    · refine Subtype.ext ((coe_toHeight (h.mem 0 t).2).trans ?_)
      show (eightShape a 1 t).2 = eightHeight c (t + 1 / 4, 0)
      simp only [eightShape, eightHeight, hc1, hac]
      norm_num
      ring
  rw [IsDiscSpaceLink.support_link]
  simp only [FramedLink.support, eightKnot, IsSmoothBand.longitudes, key]
  ext x
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, t + 1 / 4, rfl⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, t - 1 / 4, by rw [sub_add_cancel]⟩

/-- **The plumbed diagonal of slope `-1` is a figure eight.** -/
theorem isIsotopic_eight {a d c : ℝ} (ha : a ^ 2 = 1 / 100) (hd : d ≠ 0) (hac : c = -5 / 2 * a)
    (hc : |c| ≤ 1 / 4) (hc' : 1 / 8 < |c|)
    (h : IsDiscSpaceLink (n := 1) (fun _ t => plumbAngle a d (slidDiagonal (-1) (1 / 3) t, 1 / 2))
      fun _ t => ((1 : ℝ) * d) • plumbNormalAngle a (slidDiagonal (-1) (1 / 3) t)) :
    h.link.IsIsotopic (eightKnot c hc hc') := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hmid := isDiscSpaceLink_eightShape ha (v := 0) (by simp)
  refine .trans _ hmid.link _ (h.isIsotopic hmid (fun _ p => eightShape a 0 p.2)
    (fun _ p => ((1 - smoothTransition p.1) * d) • eightNormal a p.2 + smoothTransition p.1 •
        ((0 : ℝ × ℝ), (1 : ℝ)))
    (fun _ => contDiff_eightShape a contDiff_const fun _ => by simp) (fun _ => ?_)
    (fun u _ => isDiscSpaceLink_eightTurn ha hd (smoothTransition_mem u)) (fun _ t => ?_) fun _ t =>
        ?_) ?_
  · exact (((contDiff_const.sub ((smoothTransition.contDiff : ContDiff ℝ ∞ smoothTransition).comp
        contDiff_fst)).mul contDiff_const).smul
      ((contDiff_eightNormal a).comp contDiff_snd)).add
      (((smoothTransition.contDiff : ContDiff ℝ ∞ smoothTransition).comp contDiff_fst).smul
          contDiff_const)
  · obtain ⟨e1, e2⟩ := plumbAngle_slid_neg_one a d t
    simp only [smoothTransition.zero, e1, e2, sub_zero, one_mul, zero_smul, add_zero, true_and]
  · simp [smoothTransition.one]
  have hend := isDiscSpaceLink_eightShape ha h1
  refine .trans _ hend.link _
      (hmid.isIsotopic hend (fun _ p => eightShape a (smoothTransition p.1) p.2)
    (fun _ _ => ((0 : ℝ × ℝ), (1 : ℝ)))
    (fun _ => contDiff_eightShape a ((smoothTransition.contDiff : ContDiff ℝ ∞
        smoothTransition).comp contDiff_fst) fun p => smoothTransition_mem p.1)
    (fun _ => contDiff_const) (fun u _ => isDiscSpaceLink_eightShape ha (smoothTransition_mem u))
    (fun _ t => by simp [smoothTransition.zero]) fun _ t => by simp [smoothTransition.one])
    (isIsotopic_eightShape_one hac hc hc' hend)

end Canon.Skein.TwicePuncturedDisc

end
