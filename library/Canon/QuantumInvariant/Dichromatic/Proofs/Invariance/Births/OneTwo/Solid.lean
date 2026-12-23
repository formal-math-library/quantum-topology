/-
The solid torus about the oval and the tube about the circle of the exchange.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Exchange

/-!
# The solid torus of a born pair

About the oval the born level is a solid torus, about the circle over `-1` the old level is a tube,
and off their cores the exchange carries the tube onto the solid torus with the two angles
exchanged.

## Main definitions

* `HandleCalculus.birthSolid`, `HandleCalculus.ringTube`.

## Main results

* `HandleCalculus.exchangeMap_ringTube`, `HandleCalculus.exists_birthSolid_core_eq`.
-/

noncomputable section

open Set Filter Real Function
open Kirby Kirby.Straightening
open scoped ContDiff Topology

namespace HandleCalculus

/-- The four-space of the chart. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The angle of the oval at the time `t`, a quarter turn ahead. -/
def solidAngle (t : ℝ) : ℝ := 2 * π * t + π / 2

/-- The solid torus about the oval, of period one. -/
def birthSolid (x : ℝ × ℂ) : E4 :=
  Straightening.join
    (-1 + ovalRad (solidAngle x.1) (‖(1 / 8 : ℝ) • Cerf.squash x.2‖ ^ 2) •
      Complex.exp ((solidAngle x.1 : ℂ) * Complex.I))
    ((1 / 8 : ℝ) • Cerf.squash x.2)

/-- The plane point over which the tube about the circle lies. -/
def ringPoint (ζ : ℂ) : ℂ := -1 + Complex.I * ((1 / 8 : ℝ) • Cerf.squash ζ)

/-- The tube about the circle of the old level over `-1`, of period one. -/
def ringTube (x : ℝ × ℂ) : E4 :=
  Straightening.join (ringPoint x.2) (√(sheet (ringPoint x.2)) • Canon.unitPoint x.1)

/-- The normal coordinate of the solid torus is short. -/
theorem norm_solidNormal_lt (z : ℂ) : ‖(1 / 8 : ℝ) • Cerf.squash z‖ < 1 / 8 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  linarith [Cerf.norm_squash_lt_one z]

/-- Its square is below one sixty-fourth. -/
theorem sq_solidNormal_lt (z : ℂ) : ‖(1 / 8 : ℝ) • Cerf.squash z‖ ^ 2 < 1 / 64 := by
  nlinarith [norm_solidNormal_lt z, norm_nonneg ((1 / 8 : ℝ) • Cerf.squash z)]

/-- The solid torus lies in a small ball, over the oval. -/
theorem birthSolid_bounds (x : ℝ × ℂ) :
    ‖firstCoord (birthSolid x) + 1‖ < 5 / 4 ∧ ‖birthSolid x‖ < 4 ∧
      firstCoord (birthSolid x) + 1 =
        ovalRad (solidAngle x.1) (‖(1 / 8 : ℝ) • Cerf.squash x.2‖ ^ 2) •
          Complex.exp ((solidAngle x.1 : ℂ) * Complex.I) := by
  have hμ := sq_solidNormal_lt x.2
  obtain ⟨⟨h1, h2⟩, -⟩ := ovalRad_spec (solidAngle x.1)
    (Q := ‖(1 / 8 : ℝ) • Cerf.squash x.2‖ ^ 2)
    (by nlinarith [sq_nonneg ‖(1 / 8 : ℝ) • Cerf.squash x.2‖]) (by linarith)
  set ρ := ovalRad (solidAngle x.1) (‖(1 / 8 : ℝ) • Cerf.squash x.2‖ ^ 2)
  set e := Complex.exp ((solidAngle x.1 : ℂ) * Complex.I)
  have he : firstCoord (birthSolid x) + 1 = ρ • e := by
    rw [birthSolid, firstCoord_join]
    exact add_comm _ _ |>.trans (add_neg_cancel_left _ _)
  have hn : ‖ρ • e‖ = ρ := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by linarith)]
  refine ⟨by rw [he, hn]; exact h2, ?_, he⟩
  have hf : ‖firstCoord (birthSolid x)‖ ≤ 9 / 4 := by
    rw [show firstCoord (birthSolid x) = ρ • e - 1 by rw [← he, add_sub_cancel_right]]
    refine (norm_sub_le _ _).trans ?_
    rw [hn, norm_one]
    linarith
  have hs : ‖secondCoord (birthSolid x)‖ ^ 2 < 1 / 64 := by
    rw [birthSolid, secondCoord_join]
    exact hμ
  have := Kirby.Straightening.norm_sq_eq (birthSolid x)
  nlinarith [norm_nonneg (birthSolid x), norm_nonneg (firstCoord (birthSolid x))]

/-- The solid torus lies in the born level. -/
theorem birthHeight_birthSolid (x : ℝ × ℂ) : Cerf.birthHeight (birthSolid x) = 0 := by
  obtain ⟨h1, h2, he⟩ := birthSolid_bounds x
  have hμ := sq_solidNormal_lt x.2
  rw [birthHeight_eq, planeHeight_eq_ovalQ (by
    rw [← Kirby.Straightening.norm_sq_eq]; nlinarith [norm_nonneg (birthSolid x)]), he,
    (ovalRad_spec _ (by nlinarith [sq_nonneg ‖(1 / 8 : ℝ) • Cerf.squash x.2‖]) (by linarith)).2,
    birthSolid, secondCoord_join, sub_self]

/-- The last two coordinates of the solid torus. -/
theorem secondCoord_birthSolid (x : ℝ × ℂ) :
    secondCoord (birthSolid x) = (1 / 8 : ℝ) • Cerf.squash x.2 := secondCoord_join _ _

/-- The solid torus is smooth. -/
theorem contDiff_birthSolid : ContDiff ℝ ∞ birthSolid := by
  have hθ : ContDiff ℝ ∞ fun x : ℝ × ℂ => solidAngle x.1 :=
    (contDiff_const.mul contDiff_fst).add contDiff_const
  have hμ : ContDiff ℝ ∞ fun x : ℝ × ℂ => (1 / 8 : ℝ) • Cerf.squash x.2 :=
    (Cerf.contDiff_squash.comp contDiff_snd).const_smul _
  have hρ : ContDiff ℝ ∞ fun x : ℝ × ℂ =>
      ovalRad (solidAngle x.1) (‖(1 / 8 : ℝ) • Cerf.squash x.2‖ ^ 2) :=
    contDiff_iff_contDiffAt.2 fun x => ContDiffAt.comp (g := fun v : ℝ × ℝ => ovalRad v.1 v.2)
      (f := fun x : ℝ × ℂ => (solidAngle x.1, ‖(1 / 8 : ℝ) • Cerf.squash x.2‖ ^ 2)) x
      (contDiffAt_ovalRad
        (show -(1 / 8) < ‖(1 / 8 : ℝ) • Cerf.squash x.2‖ ^ 2 by
          nlinarith [sq_nonneg ‖(1 / 8 : ℝ) • Cerf.squash x.2‖])
        (show ‖(1 / 8 : ℝ) • Cerf.squash x.2‖ ^ 2 < 1 / 8 by linarith [sq_solidNormal_lt x.2]))
      (hθ.prodMk ((contDiff_norm_sq ℝ).comp hμ)).contDiffAt
  exact contDiff_join.comp ((contDiff_const.add
    (hρ.smul (((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const).cexp))).prodMk hμ)

/-- The solid torus has the period one. -/
theorem birthSolid_add_one (t : ℝ) (z : ℂ) : birthSolid (t + 1, z) = birthSolid (t, z) := by
  have h : solidAngle (t + 1) = solidAngle t + 2 * π := by simp only [solidAngle]; ring
  have e : Complex.exp (((solidAngle t + 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((solidAngle t : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [birthSolid, h, ovalRad_add_two_pi, e]

/-- The core of the solid torus covers the oval. -/
theorem exists_birthSolid_core_eq {q : E4} (h : q ∈ birthOval) : ∃ t, birthSolid (t, 0) = q := by
  obtain ⟨h1, h2, h3⟩ := h
  set v := firstCoord q + 1 with hv
  have hsmall : ‖firstCoord q‖ ^ 2 + ‖secondCoord q‖ ^ 2 ≤ 1024 := by
    have := norm_sub_le v 1
    simp only [hv, add_sub_cancel_right, norm_one] at this h3
    rw [h2, norm_zero]
    nlinarith [norm_nonneg (firstCoord q)]
  rw [birthHeight_eq, planeHeight_eq_ovalQ hsmall, h2, norm_zero, ← hv] at h1
  have hQ : ovalQ v = 0 := by linarith
  have hv0 : v ≠ 0 := fun e => by
    have := ovalQ_neg (v := v) (by rw [e, norm_zero]; norm_num)
    linarith
  refine ⟨(Complex.arg v - π / 2) / (2 * π), ?_⟩
  have hθ : solidAngle ((Complex.arg v - π / 2) / (2 * π)) = Complex.arg v := by
    simp only [solidAngle]
    field_simp [pi_ne_zero]
    ring
  have hpolar : ‖v‖ • Complex.exp ((Complex.arg v : ℂ) * Complex.I) = v := by
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have hrad : ovalRad (Complex.arg v) 0 = ‖v‖ :=
    (eq_ovalRad (by norm_num) (by norm_num) (norm_pos_iff.2 hv0) (by linarith)
      (by rw [hpolar]; exact hQ)).symm
  refine ext_coords ?_ ?_
  · simp [birthSolid, hθ, Cerf.squash, hrad, hpolar]
    simp [hv]
  · simp [birthSolid, h2, Cerf.squash]

/-- The point over which the tube lies is near `-1`. -/
theorem norm_ringPoint_add_one_lt (ζ : ℂ) : ‖ringPoint ζ + 1‖ < 1 / 8 := by
  rw [ringPoint, neg_add_eq_sub, sub_add_cancel, norm_mul, Complex.norm_I, one_mul]
  exact norm_solidNormal_lt ζ

/-- Near `-1` the sheet exceeds one half. -/
theorem sheet_ringPoint (ζ : ℂ) : 1 / 2 < sheet (ringPoint ζ) := by
  have h := norm_ringPoint_add_one_lt ζ
  have hre := abs_lt.1 ((Complex.abs_re_le_norm (ringPoint ζ + 1)).trans_lt h)
  simp only [Complex.add_re, Complex.one_re] at hre
  rw [sheet]
  nlinarith [sq_nonneg (ringPoint ζ).im, sq_nonneg ((ringPoint ζ).re),
    mul_neg_of_pos_of_neg (show (0 : ℝ) < (ringPoint ζ).re ^ 2 by nlinarith)
      (show (ringPoint ζ).re < 0 by linarith)]

/-- The tube lies in the old level. -/
theorem birthFlat_ringTube (x : ℝ × ℂ) : Cerf.birthFlat (ringTube x) = 0 := by
  rw [ringTube, birthFlat_join, norm_smul, Canon.unitPoint, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt (by linarith [sheet_ringPoint x.2]), sheet]
  ring

/-- The tube is smooth. -/
theorem contDiff_ringTube : ContDiff ℝ ∞ ringTube := by
  have hp : ContDiff ℝ ∞ fun x : ℝ × ℂ => ringPoint x.2 :=
    contDiff_const.add
      (contDiff_const.mul ((Cerf.contDiff_squash.comp contDiff_snd).const_smul _))
  have hu : ContDiff ℝ ∞ fun x : ℝ × ℂ => Canon.unitPoint x.1 := by
    have e : (fun x : ℝ × ℂ => Canon.unitPoint x.1) =
        fun x => Complex.exp (((2 * π * x.1 : ℝ) : ℂ) * Complex.I) :=
      funext fun x => by rw [Canon.unitPoint, Circle.coe_exp]
    rw [e]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      contDiff_const).cexp
  exact contDiff_join.comp (hp.prodMk (((contDiff_sheet.comp hp).sqrt fun x =>
    (lt_trans (by norm_num) (sheet_ringPoint x.2)).ne').smul hu))

/-- Off the core the exchange carries the tube onto the solid torus, the angles exchanged. -/
theorem exchangeMap_ringTube (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    exchangeMap (ringTube (u, r * Canon.unitPoint t)) =
      birthSolid (t, r * Canon.unitPoint u) := by
  -- the squeezed radius
  set s := (√(1 + r ^ 2))⁻¹ * r / 8 with hs
  have hμ : ∀ v, (1 / 8 : ℝ) • Cerf.squash (r * Canon.unitPoint v) =
      s • Canon.unitPoint v := fun v => by
    have hn : ‖(r : ℂ) * Canon.unitPoint v‖ = r := by
      rw [norm_mul, Complex.norm_real, Canon.unitPoint, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg hr.le]
    rw [Cerf.squash, hn, ← Complex.real_smul, smul_smul, smul_smul, hs]
    congr 1
    ring
  have hs0 : 0 < s := by rw [hs]; positivity
  have hnu : ∀ v, ‖Canon.unitPoint v‖ = 1 := fun v => Circle.norm_coe _
  have hns : ∀ v, ‖s • Canon.unitPoint v‖ = s := fun v => by
    rw [norm_smul, hnu, mul_one, Real.norm_of_nonneg hs0.le]
  have hs8 : s < 1 / 8 := by
    have := norm_solidNormal_lt (r * Canon.unitPoint u)
    rwa [hμ, hns] at this
  set e := Complex.exp ((solidAngle t : ℂ) * Complex.I) with he
  have hI : Complex.I * Canon.unitPoint t = e := by
    rw [he, Canon.unitPoint, Circle.coe_exp, solidAngle]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, mul_comm]
  have hne : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp : ringPoint (r * Canon.unitPoint t) = -1 + s • e := by
    rw [ringPoint, hμ, Complex.real_smul, Complex.real_smul, ← hI]
    ring
  set p := ringPoint (r * Canon.unitPoint t) with hpdef
  have hsheet := sheet_ringPoint (r * Canon.unitPoint t)
  rw [← hpdef] at hsheet
  have hp1 : p + 1 = s • e := by rw [hp]; abel
  have hpne : p ≠ -1 := fun h => by
    rw [h, neg_add_cancel] at hp1
    have := congrArg (fun z : ℂ => ‖z‖) hp1
    rw [norm_zero, norm_smul, hne, mul_one, Real.norm_of_nonneg hs0.le] at this
    exact hs0.ne this
  set ρ := ovalRad (solidAngle t) (s ^ 2)
  have hs2 : s ^ 2 < 1 / 64 := by nlinarith
  obtain ⟨hmem, hpush⟩ := ovalPush_ovalRad (solidAngle t) (pow_pos hs0 2) (Q := s ^ 2)
    (by linarith)
  have hD : exchangePlane p = -1 + ρ • e := by
    refine exchangePlane_eq hpne (by rwa [add_comm, add_neg_cancel_left, he]) ?_
    rw [shift_eq_self (by linarith), hp1, add_comm (-1 : ℂ), add_assoc, neg_add_cancel, add_zero,
      he, hpush, sqrt_sq hs0.le]
  have hQ : exchangeScale p = s ^ 2 / sheet p := by
    obtain ⟨⟨h1, h2⟩, hroot⟩ :=
      ovalRad_spec (solidAngle t) (Q := s ^ 2) (by nlinarith) (by linarith)
    refine exchangeScale_eq hpne (by linarith) (by positivity) ?_
    have hn : ‖exchangePlane p‖ ≤ 9 / 4 := by
      rw [hD]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_one, norm_smul, hne, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ ρ)]
      linarith
    rw [div_mul_cancel₀ _ (show sheet p ≠ 0 by linarith),
      planeHeight_eq_ovalQ (by nlinarith [norm_nonneg (exchangePlane p)]), hD,
      show -1 + ρ • e + 1 = ρ • e by abel, hroot, sub_self]
  rw [ringTube, exchangeMap, firstCoord_join, secondCoord_join, ← hpdef, birthSolid, hD, hμ, hns]
  refine congrArg _ ?_
  rw [hQ, smul_smul, Real.sqrt_div (sq_nonneg s), sqrt_sq hs0.le,
    div_mul_cancel₀ _ (sqrt_pos.2 (show (0 : ℝ) < sheet p by linarith)).ne']

/-- The core of the tube covers the circle. -/
theorem exists_ringTube_core_eq {q : E4} (h : q ∈ birthRing) : ∃ u, ringTube (u, 0) = q := by
  obtain ⟨h1, h2⟩ := h
  have hs := sheet_eq_of_birthFlat h1
  rw [h2, sheet_neg_one] at hs
  refine ⟨Complex.arg (secondCoord q) / (2 * π), ?_⟩
  have hu : Canon.unitPoint (Complex.arg (secondCoord q) / (2 * π)) =
      Complex.exp ((Complex.arg (secondCoord q) : ℂ) * Complex.I) := by
    rw [Canon.unitPoint, Circle.coe_exp]
    congr 3
    field_simp [pi_ne_zero]
  have hp : ringPoint 0 = -1 := by simp [ringPoint, Cerf.squash]
  refine ext_coords ?_ ?_
  · simp [ringTube, hp, h2]
  · rw [ringTube, secondCoord_join, hp, sheet_neg_one, hu, Complex.real_smul, ← hs,
      sqrt_sq (norm_nonneg _), Complex.norm_mul_exp_arg_mul_I]

/-- The core of the tube lies on the circle. -/
theorem ringTube_core_mem (u : ℝ) : ringTube (u, 0) ∈ birthRing :=
  ⟨birthFlat_ringTube _, by simp [ringTube, ringPoint, Cerf.squash]⟩

/-- The core of the solid torus lies on the oval. -/
theorem birthSolid_core_mem (t : ℝ) : birthSolid (t, 0) ∈ birthOval :=
  ⟨birthHeight_birthSolid _, by simp [birthSolid, Cerf.squash], (birthSolid_bounds _).1.le⟩

end HandleCalculus

end
