/-
Radial maps and the pressing near the axes of the cylinder.
-/
import Canon.Lemmas.Manifold.CapDomain
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Ray

/-!
# Radial maps near the axes

The frame of a radial map is positive when its directions turn positively and its radius grows.
Near the middle of a face and near the equator of the side the pressing and the radius of the
shell are given by smooth formulas.

## Main results

* `BordismPresentation.ModularFunctor.det3_fderiv_radial_pos`, `det3_fderiv_shear_pos`.
* `BordismPresentation.ModularFunctor.pressMap_of_face`, `pressMap_of_side`.
* `BordismPresentation.ModularFunctor.deriv_shellRadius_pos`.
* `BordismPresentation.ModularFunctor.contDiffAt_det3_pressed_shell`.
-/

open scoped ContDiff Topology
open Set Filter RibbonGraphB Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

section Frames

/-- A linear map of the plane into space multiplies the determinants by the areas. -/
theorem det3_map_map (v : ℝ × ℝ × ℝ) (L : ℂ →L[ℝ] ℝ × ℝ × ℝ) (a b : ℂ) :
    det3 v (L a) (L b) = complexCross a b * det3 v (L 1) (L Complex.I) := by
  have h : ∀ c : ℂ, L c = c.re • L 1 + c.im • L Complex.I := fun c => by
    conv_lhs => rw [show c = c.re • (1 : ℂ) + c.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [h a, h b]
  simp only [det3, complexCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem fderiv_slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℂ × ℝ → X}
    {p : ℂ × ℝ} (hf : DifferentiableAt ℝ f p) (a : ℂ) :
    fderiv ℝ f p (a, 0) = fderiv ℝ (fun w => f (w, p.2)) p.1 a := by
  have h : HasFDerivAt (fun w => f (w, p.2)) _ p.1 := hf.hasFDerivAt.comp p.1
    ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
  simpa using (congrArg (· a) h.fderiv).symm

theorem fderiv_slice_time {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℂ × ℝ → X}
    {p : ℂ × ℝ} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (0, 1) = deriv (fun t => f (p.1, t)) p.2 :=
  (hf.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm

/-- A motion of the plane with positive Jacobian keeps a frame over the plane positive. -/
theorem det3_fderiv_shear_pos {G : ℂ × ℝ → ℝ × ℝ × ℝ} {u : ℂ × ℝ → ℂ} {p : ℂ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hG : DifferentiableAt ℝ G (u p, p.2))
    (hu' : 0 < complexCross (fderiv ℝ u p (1, 0)) (fderiv ℝ u p (Complex.I, 0)))
    (hG' : 0 < det3 (fderiv ℝ G (u p, p.2) (1, 0)) (fderiv ℝ G (u p, p.2) (Complex.I, 0))
      (fderiv ℝ G (u p, p.2) (0, 1))) :
    0 < det3 (fderiv ℝ (fun q => G (u q, q.2)) p (1, 0))
      (fderiv ℝ (fun q => G (u q, q.2)) p (Complex.I, 0))
      (fderiv ℝ (fun q => G (u q, q.2)) p (0, 1)) := by
  have h : HasFDerivAt (fun q => G (u q, q.2)) _ p := hG.hasFDerivAt.comp p
    (hu.hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  rw [h.fderiv]
  set M := fderiv ℝ G (u p, p.2)
  have hM : ∀ (c : ℂ) (r : ℝ),
      M (c, r) = c.re • M (1, 0) + c.im • M (Complex.I, 0) + r • M (0, 1) := fun c r => by
    conv_lhs => rw [show ((c, r) : ℂ × ℝ) = c.re • ((1, 0) : ℂ × ℝ) + c.im • (Complex.I, 0) +
      r • (0, 1) from Prod.ext (by apply Complex.ext <;> simp) (by simp)]
    simp only [map_add, map_smul]
  refine (mul_pos hu' hG').trans_eq ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd']
  rw [hM (fderiv ℝ u p (1, 0)), hM (fderiv ℝ u p (Complex.I, 0)), hM (fderiv ℝ u p (0, 1))]
  simp only [det3, complexCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- **The frame of a radial map is positive.** -/
theorem det3_fderiv_radial_pos {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {B : ℂ → ℝ × ℝ × ℝ} {R : ℂ × ℝ → ℝ} {p : ℂ × ℝ} {a b : ℝ}
    (hB : DifferentiableAt ℝ B p.1) (hR : DifferentiableAt ℝ R p)
    (hB' : 0 < det3 (B p.1) (fderiv ℝ B p.1 1) (fderiv ℝ B p.1 Complex.I))
    (hR₀ : 0 < R p) (hR' : 0 < fderiv ℝ R p (0, 1)) (hΦ : HasFDerivAt Φ L (R p • B p.1))
    (hL : ∀ v, L v = (a * v.1, a * v.2.1, b * v.2.2)) (ha : 0 < a) (hb : 0 < b) :
    0 < det3 (fderiv ℝ (fun q => Φ (R q • B q.1)) p (1, 0))
      (fderiv ℝ (fun q => Φ (R q • B q.1)) p (Complex.I, 0))
      (fderiv ℝ (fun q => Φ (R q • B q.1)) p (0, 1)) := by
  have h : HasFDerivAt (fun q => Φ (R q • B q.1)) _ p := hΦ.comp p (hR.hasFDerivAt.fun_smul
    (hB.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))))
  rw [h.fderiv]
  refine (show 0 < a ^ 2 * b * (R p) ^ 2 * fderiv ℝ R p (0, 1) *
    det3 (B p.1) (fderiv ℝ B p.1 1) (fderiv ℝ B p.1 Complex.I) by positivity).trans_eq ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', hL, map_zero, smul_zero,
    zero_add, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

end Frames

section Band

theorem contDiff_bandDir : ContDiff ℝ ∞ bandDir := by
  have hre : ContDiff ℝ ∞ fun y : ℂ => bandWidth * y.re :=
    contDiff_const.mul Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun y : ℂ => 2 * Real.pi * y.im :=
    contDiff_const.mul Complex.imCLM.contDiff
  exact ((Real.contDiff_cosh.comp hre).inv fun y => (Real.cosh_pos _).ne').smul
    (him.cos.prodMk (him.sin.neg.prodMk (Real.contDiff_sinh.comp hre)))

/-- The directions of the band turn positively about the outward normal. -/
theorem det3_bandDir_pos (y : ℂ) :
    0 < det3 (bandDir y) (fderiv ℝ bandDir y 1) (fderiv ℝ bandDir y Complex.I) := by
  set m : ℂ → ℝ × ℝ × ℝ := fun z => (Real.cos (2 * Real.pi * z.im),
    -Real.sin (2 * Real.pi * z.im), Real.sinh (bandWidth * z.re))
  set r : ℂ → ℝ := fun z => (Real.cosh (bandWidth * z.re))⁻¹
  have hre : HasFDerivAt (fun z : ℂ => bandWidth * z.re) (bandWidth • Complex.reCLM) y :=
    Complex.reCLM.hasFDerivAt.const_mul _
  have him : HasFDerivAt (fun z : ℂ => 2 * Real.pi * z.im) ((2 * Real.pi) • Complex.imCLM) y :=
    Complex.imCLM.hasFDerivAt.const_mul _
  have hm : HasFDerivAt m _ y := him.cos.prodMk (him.sin.neg.prodMk hre.sinh)
  obtain ⟨r', hr⟩ : ∃ r', HasFDerivAt r r' y :=
    ⟨_, ((hre.cosh.differentiableAt).inv (Real.cosh_pos _).ne').hasFDerivAt⟩
  rw [show bandDir = fun z => r z • m z from rfl, (hr.fun_smul hm).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [det3_scale]
  have hc := Real.cosh_pos (bandWidth * y.re)
  have hbw := bandWidth_pos
  refine (show 0 < r y ^ 3 * (2 * Real.pi * bandWidth * Real.cosh (bandWidth * y.re)) by
    positivity).trans_eq ?_
  congr 1
  simp [det3, m]
  linear_combination (-(2 * Real.pi * bandWidth * Real.cosh (bandWidth * y.re))) *
    Real.cos_sq_add_sin_sq (2 * Real.pi * y.im)

end Band

section Press

theorem axisDist_smul {r : ℝ} (hr : 0 ≤ r) (d : ℝ × ℝ × ℝ) :
    axisDist (r • d) = r * axisDist d := by
  obtain ⟨a, b, c⟩ := d
  simp only [Prod.smul_mk, smul_eq_mul]
  rw [axisDist_mul, abs_of_nonneg hr]
  rfl

theorem faceDist_smul {r : ℝ} (hr : 0 ≤ r) (d : ℝ × ℝ × ℝ) :
    faceDist (r • d) = r * faceDist d := by
  simp only [faceDist, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hr, mul_div_assoc]

theorem faceDist_le_abs (p : ℝ × ℝ × ℝ) : faceDist p ≤ |p.2.2| :=
  div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 (by norm_num))

/-- Near the middle of a face only the discs are moved, by the weight one. -/
theorem pressMap_of_face {p : ℝ × ℝ × ℝ} (h : axisDist p ≤ faceDist p / 4) (h₀ : 0 < faceDist p) :
    pressMap p =
      ((1 + smoothStep (4 / 5) (9 / 10) (faceDist p) * ((faceDist p)⁻¹ - 1)) * p.1,
        (1 + smoothStep (4 / 5) (9 / 10) (faceDist p) * ((faceDist p)⁻¹ - 1)) * p.2.1, p.2.2) := by
  rw [pressMap, facePress_eq,
    sidePress_of_far (by linarith [faceDist_le_abs p] : axisDist p / 2 ≤ |p.2.2|),
    pressWeight_of_le ((div_le_iff₀ h₀).2 (by linarith)), mul_one, one_mul]

/-- Near the equator of the side only the heights are moved, by the weight one. -/
theorem pressMap_of_side {p : ℝ × ℝ × ℝ} (h : |p.2.2| ≤ axisDist p / 4) (h₀ : 0 < axisDist p) :
    pressMap p = (p.1, p.2.1,
      (1 + smoothStep (4 / 5) (9 / 10) (axisDist p) * ((axisDist p)⁻¹ - 1)) * p.2.2) := by
  rw [pressMap, sidePress_eq,
    facePress_of_far (by linarith [faceDist_le_abs p] : faceDist p / 2 ≤ axisDist p),
    pressWeight_of_le ((div_le_iff₀ h₀).2 (by linarith)), mul_one, one_mul, one_mul]

theorem contDiffAt_faceDist {p : ℝ × ℝ × ℝ} (h : p.2.2 ≠ 0) : ContDiffAt ℝ ∞ faceDist p :=
  ((contDiffAt_abs h).comp p contDiff_snd.snd.contDiffAt).div_const _

theorem contDiffAt_axisDist {p : ℝ × ℝ × ℝ} (h : 0 < axisDist p) : ContDiffAt ℝ ∞ axisDist p :=
  ((contDiff_fst.pow 2).add (contDiff_snd.fst.pow 2)).contDiffAt.sqrt (Real.sqrt_pos.1 h).ne'

/-- The factor of the pressing with the weight one. -/
theorem contDiffAt_pressFactor_one {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun x => 1 + smoothStep (4 / 5) (9 / 10) x * (x⁻¹ - 1)) x ∧
      0 < 1 + smoothStep (4 / 5) (9 / 10) x * (x⁻¹ - 1) := by
  refine ⟨contDiffAt_const.add ((contDiff_smoothStep _ _).contDiffAt.mul
    ((contDiffAt_inv ℝ hx.ne').sub contDiffAt_const)), ?_⟩
  have h0 := smoothStep_nonneg (4 / 5) (9 / 10) x
  have h1 := smoothStep_le_one (4 / 5) (9 / 10) x
  have h2 := inv_pos.2 hx
  rcases h1.eq_or_lt with e | e
  · rw [e]
    linarith
  · nlinarith

/-- At the middle of a face and at the equator of the side the pressing is smooth, with a
positive diagonal derivative. -/
theorem contDiffAt_pressMap_axes {p : ℝ × ℝ × ℝ}
    (hp : p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 ≠ 0 ∨ p.2.2 = 0 ∧ 0 < axisDist p) :
    ContDiffAt ℝ ∞ pressMap p ∧ ∃ (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) (a b : ℝ), 0 < a ∧ 0 < b ∧
      HasFDerivAt pressMap L p ∧ ∀ v, L v = (a * v.1, a * v.2.1, b * v.2.2) := by
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h3, ha⟩
  · set g := fun q => 1 + smoothStep (4 / 5) (9 / 10) (faceDist q) * ((faceDist q)⁻¹ - 1)
    have hf : 0 < faceDist p := div_pos (abs_pos.2 h3) (by positivity)
    have hax : axisDist p = 0 := by simp [axisDist, h1, h2]
    have he : pressMap =ᶠ[𝓝 p] fun q => (g q * q.1, g q * q.2.1, q.2.2) := by
      filter_upwards [continuousAt_const.eventually_lt continuous_faceDist.continuousAt hf,
        continuous_axisDist.continuousAt.eventually_lt
          (continuous_faceDist.continuousAt.div_const 4) (by rw [hax]; linarith)] with q hq hq'
      exact pressMap_of_face hq'.le hq
    have hg : ContDiffAt ℝ ∞ g p :=
      (contDiffAt_pressFactor_one hf).1.comp p (contDiffAt_faceDist h3)
    have hg' := (hg.differentiableAt (by simp)).hasFDerivAt
    refine ⟨((hg.mul contDiffAt_fst).prodMk ((hg.mul contDiff_snd.fst.contDiffAt).prodMk
      contDiff_snd.snd.contDiffAt)).congr_of_eventuallyEq he, _, g p, 1,
      (contDiffAt_pressFactor_one hf).2, one_pos,
      ((hg'.mul hasFDerivAt_fst).prodMk ((hg'.mul (hasFDerivAt_fst.comp p hasFDerivAt_snd)).prodMk
        (hasFDerivAt_snd.comp p hasFDerivAt_snd))).congr_of_eventuallyEq he, fun v => ?_⟩
    simp [h1, h2]
  · set g := fun q => 1 + smoothStep (4 / 5) (9 / 10) (axisDist q) * ((axisDist q)⁻¹ - 1)
    have he : pressMap =ᶠ[𝓝 p] fun q => (q.1, q.2.1, g q * q.2.2) := by
      filter_upwards [continuousAt_const.eventually_lt continuous_axisDist.continuousAt ha,
        (continuous_snd.snd.abs.continuousAt).eventually_lt
          (continuous_axisDist.continuousAt.div_const 4) (by simp [h3, ha])] with q hq hq'
      exact pressMap_of_side hq'.le hq
    have hg : ContDiffAt ℝ ∞ g p :=
      (contDiffAt_pressFactor_one ha).1.comp p (contDiffAt_axisDist ha)
    have hg' := (hg.differentiableAt (by simp)).hasFDerivAt
    refine ⟨(contDiffAt_fst.prodMk (contDiff_snd.fst.contDiffAt.prodMk
      (hg.mul contDiff_snd.snd.contDiffAt))).congr_of_eventuallyEq he, _, 1, g p, one_pos,
      (contDiffAt_pressFactor_one ha).2,
      (hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
        (hg'.mul (hasFDerivAt_snd.comp p hasFDerivAt_snd)))).congr_of_eventuallyEq he,
      fun v => ?_⟩
    simp [h3]

end Press

section Radius

theorem faceShare_eq (d : ℝ × ℝ × ℝ) :
    faceShare d = max 0 (2 * (faceDist d / dirGauge d) - 1) := by
  rw [faceShare, exitFactor_eq, faceDist]
  congr 2
  ring

/-- In the directions to a face. -/
theorem shellRadius_of_face {d : ℝ × ℝ × ℝ} (h : axisDist d ≤ faceDist d) (h₀ : 0 < faceDist d)
    (t : ℝ) : shellRadius t d = (1 - smoothStep (1 / 8) (3 / 16) t) * ((1 + t) / 8) +
      smoothStep (1 / 8) (3 / 16) t * (faceProfile t / faceDist d) := by
  have hg : dirGauge d = faceDist d := max_eq_right h
  rw [shellRadius, faceShare_eq, exitFactor_eq, hg, div_self h₀.ne',
    show max (0 : ℝ) (2 * 1 - 1) = 1 by norm_num]
  ring

/-- In the directions to the middle of the side. -/
theorem shellRadius_of_side {d : ℝ × ℝ × ℝ} (h : 2 * faceDist d ≤ axisDist d)
    (h₀ : 0 < axisDist d) (t : ℝ) :
    shellRadius t d = (1 - smoothStep (1 / 8) (3 / 16) t) * ((1 + t) / 8) +
      smoothStep (1 / 8) (3 / 16) t * (sideProfile t / axisDist d) := by
  have hg : dirGauge d = axisDist d := max_eq_left (by linarith [faceDist_nonneg d])
  have hle : 2 * (faceDist d / axisDist d) - 1 ≤ 0 := by
    rw [← mul_div_assoc, sub_nonpos, div_le_one h₀]
    exact h
  rw [shellRadius, faceShare_eq, exitFactor_eq, hg, max_eq_left hle]
  ring

theorem hasDerivAt_faceProfile (t : ℝ) : HasDerivAt faceProfile
    (Real.cosh (bandWidth / 2 * (1 - (1 - t) / 64)) * (bandWidth / 2 * (1 / 64)) / √3) t := by
  have h := (((((hasDerivAt_id t).const_sub 1).div_const 64).const_sub 1).const_mul
    (bandWidth / 2)).sinh.div_const (√3)
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

theorem hasDerivAt_sideProfile (t : ℝ) :
    HasDerivAt sideProfile (Real.exp (-((1 - t) / 64)) * (1 / 64)) t := by
  have h := (((hasDerivAt_id t).const_sub 1).div_const 64).neg.exp
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.neg_apply]
  ring

/-- **The distance from the centre grows with positive speed.** -/
theorem deriv_shellRadius_pos {d : ℝ × ℝ × ℝ} (hd : d ∈ unitDirs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < deriv (fun s => shellRadius s d) t := by
  have hs : HasDerivAt (smoothStep (1 / 8) (3 / 16)) (deriv (smoothStep (1 / 8) (3 / 16)) t) t :=
    ((contDiff_smoothStep _ _).differentiable (by simp) t).hasDerivAt
  have hline : HasDerivAt (fun s : ℝ => (1 + s) / 8) (1 / 8) t :=
    ((hasDerivAt_id t).const_add 1).div_const 8
  have h : HasDerivAt (fun s => shellRadius s d) _ t := ((hs.const_sub 1).mul hline).add
    (hs.mul ((((hasDerivAt_faceProfile t).const_mul (faceShare d)).add
      ((hasDerivAt_sideProfile t).const_mul (1 - faceShare d))).mul_const (exitFactor d)))
  rw [h.deriv]
  simp only [exitFactor_eq]
  have hT := one_quarter_le_target hd ht
  simp only [boundaryProfile] at hT
  obtain ⟨a0, a1⟩ := faceShare_mem d
  have hs0 : 0 ≤ deriv (smoothStep (1 / 8) (3 / 16)) t := deriv_smoothStep_nonneg (by norm_num) t
  have c0 := smoothStep_nonneg (1 / 8) (3 / 16) t
  have c1 := smoothStep_le_one (1 / 8) (3 / 16) t
  have hg := inv_pos.2 (dirGauge_pos hd)
  have hbw := bandWidth_pos
  set fd := Real.cosh (bandWidth / 2 * (1 - (1 - t) / 64)) * (bandWidth / 2 * (1 / 64)) / √3
  set sd := Real.exp (-((1 - t) / 64)) * (1 / 64)
  set σ := deriv (smoothStep (1 / 8) (3 / 16)) t
  set c := smoothStep (1 / 8) (3 / 16) t
  have hfd : 0 < fd := by positivity
  have hsd : 0 < sd := by positivity
  have hP : 0 < faceShare d * fd + (1 - faceShare d) * sd := by
    rcases a0.eq_or_lt with e | e
    · rw [← e]
      linarith
    · nlinarith
  have h1 : 0 ≤ σ * ((faceShare d * faceProfile t + (1 - faceShare d) * sideProfile t) *
      (dirGauge d)⁻¹ - (1 + t) / 8) := mul_nonneg hs0 (by linarith [ht.2])
  have h2 : 0 < (1 - c) / 8 +
      c * ((faceShare d * fd + (1 - faceShare d) * sd) * (dirGauge d)⁻¹) := by
    rcases c1.eq_or_lt with e | e
    · rw [e]
      linarith [mul_pos hP hg]
    · nlinarith [mul_nonneg c0 (mul_pos hP hg).le]
  linarith

/-- **The pressed shell over directions moved in the plane is regular and positive at the
middles of the faces and on the equator of the side.** -/
theorem contDiffAt_det3_pressed_shell {B : ℂ → ℝ × ℝ × ℝ} {z : ℂ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hB : ContDiffAt ℝ ∞ B z) (hu : B z ∈ unitDirs)
    (hB' : 0 < det3 (B z) (fderiv ℝ B z 1) (fderiv ℝ B z Complex.I))
    (hax : (B z).1 = 0 ∧ (B z).2.1 = 0 ∨ (B z).2.2 = 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => pressMap (shellRadius q.2 (B q.1) • B q.1)) (z, t) ∧
      0 < det3
        (fderiv ℝ (fun q : ℂ × ℝ => pressMap (shellRadius q.2 (B q.1) • B q.1)) (z, t) (1, 0))
        (fderiv ℝ (fun q : ℂ × ℝ => pressMap (shellRadius q.2 (B q.1) • B q.1)) (z, t)
          (Complex.I, 0))
        (fderiv ℝ (fun q : ℂ × ℝ => pressMap (shellRadius q.2 (B q.1) • B q.1)) (z, t) (0, 1)) := by
  have hunit : (B z).1 ^ 2 + (B z).2.1 ^ 2 + (B z).2.2 ^ 2 = 1 := hu
  have hBc : ContinuousAt (fun q : ℂ × ℝ => B q.1) (z, t) :=
    hB.continuousAt.comp' continuous_fst.continuousAt
  have hB1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => B q.1) (z, t) := hB.comp (z, t) contDiffAt_fst
  have hprof : ContDiff ℝ ∞ (fun q : ℂ × ℝ => faceProfile q.2) ∧
      ContDiff ℝ ∞ (fun q : ℂ × ℝ => sideProfile q.2) := by
    refine ⟨?_, ?_⟩
    · unfold faceProfile
      fun_prop
    · unfold sideProfile
      fun_prop
  have hR : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => shellRadius q.2 (B q.1)) (z, t) := by
    have hc := ((contDiff_smoothStep (1 / 8) (3 / 16)).comp
      (contDiff_snd (E := ℂ) (F := ℝ))).contDiffAt (x := (z, t))
    have hline : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => (1 + q.2) / 8) (z, t) := by fun_prop
    rcases hax with ⟨h1, h2⟩ | h3
    · have hne : (B z).2.2 ≠ 0 := by
        intro h0
        norm_num [h1, h2, h0] at hunit
      have hf : 0 < faceDist (B z) := div_pos (abs_pos.2 hne) (by positivity)
      have hd : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => faceDist (B q.1)) (z, t) :=
        ContDiffAt.comp (g := faceDist) (f := fun q : ℂ × ℝ => B q.1) (z, t)
          (contDiffAt_faceDist hne) hB1
      refine (((contDiffAt_const (c := (1 : ℝ))).sub hc).mul hline |>.add
        (hc.mul (hprof.1.contDiffAt.div
        hd hf.ne'))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt
          (continuous_faceDist.continuousAt.comp' hBc) hf,
        (continuous_axisDist.continuousAt.comp' hBc).eventually_lt
          (continuous_faceDist.continuousAt.comp' hBc)
          (show axisDist (B z) < faceDist (B z) by simpa [axisDist, h1, h2] using hf)]
        with q hq hq'
      exact shellRadius_of_face hq'.le hq q.2
    · have ha : 0 < axisDist (B z) := Real.sqrt_pos.2 (by rw [h3] at hunit; linarith)
      have hd : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => axisDist (B q.1)) (z, t) :=
        ContDiffAt.comp (g := axisDist) (f := fun q : ℂ × ℝ => B q.1) (z, t)
          (contDiffAt_axisDist ha) hB1
      refine (((contDiffAt_const (c := (1 : ℝ))).sub hc).mul hline |>.add
        (hc.mul (hprof.2.contDiffAt.div
        hd ha.ne'))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt
          (continuous_axisDist.continuousAt.comp' hBc) ha,
        ((continuous_faceDist.continuousAt.comp' hBc).const_mul 2).eventually_lt
          (continuous_axisDist.continuousAt.comp' hBc)
          (show 2 * faceDist (B z) < axisDist (B z) by simpa [faceDist, h3] using ha)]
        with q hq hq'
      exact shellRadius_of_side hq'.le hq q.2
  set ρ := shellRadius t (B z)
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) (shellRadius_mem hu ht).1
  have hp : (ρ • B z).1 = 0 ∧ (ρ • B z).2.1 = 0 ∧ (ρ • B z).2.2 ≠ 0 ∨
      (ρ • B z).2.2 = 0 ∧ 0 < axisDist (ρ • B z) := by
    rcases hax with ⟨h1, h2⟩ | h3
    · refine Or.inl ⟨by simp [h1], by simp [h2], ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul]
      refine mul_ne_zero hρ.ne' fun h0 => ?_
      norm_num [h1, h2, h0] at hunit
    · refine Or.inr ⟨by simp [h3], ?_⟩
      rw [axisDist_smul hρ.le]
      exact mul_pos hρ (Real.sqrt_pos.2 (by rw [h3] at hunit; linarith))
  obtain ⟨hP, L, a, b, ha, hb, hL, hL'⟩ := contDiffAt_pressMap_axes hp
  refine ⟨hP.comp (f := fun q : ℂ × ℝ => shellRadius q.2 (B q.1) • B q.1) (z, t) (hR.fun_smul hB1),
    det3_fderiv_radial_pos (p := (z, t))
    (hB.differentiableAt (by simp)) (hR.differentiableAt (by simp)) hB' hρ ?_ hL hL' ha hb⟩
  rw [fderiv_slice_time (hR.differentiableAt (by simp))]
  exact deriv_shellRadius_pos hu ht

end Radius

end BordismPresentation.ModularFunctor

end
