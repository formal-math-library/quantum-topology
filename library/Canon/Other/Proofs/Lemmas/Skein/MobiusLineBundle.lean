import Canon.Other.Proofs.Lemmas.Skein.MobiusBundle
import Canon.Other.Proofs.Skein.IntervalBundle
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The oriented line bundle over the Möbius band

The product of the circle with the plane is a line bundle over the open Möbius band: over
`(exp 2πit, s exp πit)` lies the line through `s exp πit` in the direction `i exp πit`. This
direction comes back reversed after one turn, so the bundle twists along the core, and its total
space is orientable although the band is not.
-/

noncomputable section

open Complex Set
open scoped Manifold ContDiff Real

namespace Canon.MobiusBand

/-- The unit vector across which the band runs, over the angle `a` in full turns. -/
def crossDir (a : ℝ) : ℂ := exp ((π * a : ℝ) * I)

theorem crossDir_ne_zero (a : ℝ) : crossDir a ≠ 0 := exp_ne_zero _

theorem crossDir_add_one (a : ℝ) : crossDir (a + 1) = -crossDir a := by
  rw [crossDir, crossDir, show ((π * (a + 1) : ℝ) : ℂ) * I = (π * a : ℝ) * I + π * I by
    push_cast; ring, exp_add, exp_pi_mul_I, mul_neg_one]

theorem contDiff_crossDir : ContDiff ℝ ∞ crossDir :=
  ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

theorem wrap_snd (v : EuclideanSpace ℝ (Fin 2)) :
    (wrap v).val.2 = (v 1 : ℂ) * crossDir (v 0) := rfl

/-- The coordinates, at the angle `t₀`, of the foot of a point of the circle times the plane. -/
def footCoord (t₀ : ℝ) (x : Circle × ℂ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[angle t₀ x.1, (x.2 / crossDir (angle t₀ x.1)).re]

theorem footCoord_mem_range (x : Circle × ℂ) :
    ((x.1 : ℂ), (x.2 + (x.1 : ℂ) * starRingEnd ℂ x.2) / 2) = wrapAmbient (footCoord 0 x) ∧
      ∀ t₀, wrapAmbient (footCoord t₀ x) = wrapAmbient (footCoord 0 x) := by
  have key : ∀ t₀, wrapAmbient (footCoord t₀ x) =
      ((x.1 : ℂ), (x.2 + (x.1 : ℂ) * starRingEnd ℂ x.2) / 2) := fun t₀ => by
    set a := angle t₀ x.1 with ha
    have h1 : exp ((2 * π * a : ℝ) * I) = (x.1 : ℂ) := by
      rw [← Circle.coe_exp, ha, exp_angle]
    refine Prod.ext ?_ ?_
    · simpa [wrapAmbient, footCoord, ← ha] using h1
    · show ((x.2 / crossDir a).re : ℂ) * crossDir a = _
      have hc : starRingEnd ℂ (crossDir a) = (crossDir a)⁻¹ := by
        rw [crossDir, ← exp_conj, ← exp_neg, map_mul, conj_ofReal, conj_I, mul_neg]
      have hsq : crossDir a * crossDir a = (x.1 : ℂ) := by
        rw [← h1, crossDir, ← exp_add]
        congr 1
        push_cast
        ring
      rw [re_eq_add_conj, map_div₀, hc, ← hsq]
      have := crossDir_ne_zero a
      field_simp
  exact ⟨(key 0).symm, fun t₀ => (key t₀).trans (key 0).symm⟩

/-- The projection of the circle times the plane onto the Möbius band. -/
def flatten (x : Circle × ℂ) : Space :=
  ⟨((x.1 : ℂ), (x.2 + (x.1 : ℂ) * starRingEnd ℂ x.2) / 2),
    footCoord 0 x, (footCoord_mem_range x).1.symm⟩

theorem flatten_eq (t₀ : ℝ) (x : Circle × ℂ) : flatten x = wrap (footCoord t₀ x) :=
  Subtype.ext ((footCoord_mem_range x).1.trans ((footCoord_mem_range x).2 t₀).symm)

theorem base_flatten (x : Circle × ℂ) : base (flatten x) = x.1 := Circle.ext rfl

theorem contMDiff_flatten : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 2) ∞ flatten := fun x => by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      (!₂[p.1, (p.2 / crossDir p.1).re] : EuclideanSpace ℝ (Fin 2)) := by
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.2 / crossDir p.1).re := by
      simp only [div_eq_mul_inv]
      exact reCLM.contDiff.comp
        (contDiff_snd.mul ((contDiff_crossDir.comp contDiff_fst).inv fun p => crossDir_ne_zero _))
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp
    exacts [contDiff_fst, h2]
  refine ((contMDiff_wrap.comp hd.contMDiff).contMDiffAt.comp x
    (((contMDiffAt_angle _ (base_mem_arc x.1)).comp x contMDiff_fst.contMDiffAt).prodMk_space
      contMDiff_snd.contMDiffAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => flatten_eq (angle 0 x.1) y)

/-- The band in the circle times the plane: the zero section of the bundle. -/
def zeroSection (v : Space) : Circle × ℂ := (base v, v.val.2)

theorem contMDiff_snd_val : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun v : Space => v.val.2 := fun p => by
  have hd : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) => (u 1 : ℂ) * crossDir (u 0) :=
    (ofRealCLM.contDiff.comp (contDiff_coord 1)).mul (contDiff_crossDir.comp (contDiff_coord 0))
  have hp := base_mem_arc (base p)
  set t := angle 0 (base p)
  refine (hd.contMDiff.contMDiffAt.comp p (contMDiffAt_chart_symm t hp)).congr_of_eventuallyEq ?_
  filter_upwards [((arc t).isOpen.preimage contMDiff_base.continuous).mem_nhds hp] with q hq
  exact (congrArg (fun y : Space => y.val.2) ((chart t).right_inv hq)).symm

theorem contMDiff_zeroSection : ContMDiff (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ zeroSection :=
  contMDiff_base.prodMk contMDiff_snd_val

theorem flatten_zeroSection (v : Space) : flatten (zeroSection v) = v := by
  obtain ⟨u, rfl⟩ := surjective_wrap v
  refine Subtype.ext (Prod.ext rfl ?_)
  show ((wrap u).val.2 + (wrap u).val.1 * starRingEnd ℂ (wrap u).val.2) / 2 = (wrap u).val.2
  rw [show (wrap u).val.1 = exp ((2 * π * u 0 : ℝ) * I) from rfl, wrap_snd]
  simp only [crossDir, map_mul, conj_ofReal, ← exp_conj, conj_I, mul_neg, exp_neg]
  have h := exp_ne_zero ((π * u 0 : ℝ) * I)
  rw [show ((2 * π * u 0 : ℝ) : ℂ) * I = (π * u 0 : ℝ) * I + (π * u 0 : ℝ) * I by
    push_cast; ring, exp_add]
  field_simp
  ring

theorem im_zeroSection_div (t₀ : ℝ) (v : Space) :
    (v.val.2 / crossDir (angle t₀ (base v))).im = 0 := by
  have h := congrArg (fun y : Space => y.val.2)
    ((flatten_zeroSection v).symm.trans (flatten_eq t₀ (zeroSection v)))
  simp only [wrap_snd] at h
  rw [show v.val.2 = _ from h, show footCoord t₀ (zeroSection v) 0 = angle t₀ (base v) from rfl,
    mul_div_cancel_right₀ _ (crossDir_ne_zero _), ofReal_im]

/-- The part of the band over an arc of the circle. -/
abbrev bandOver (t₀ : ℝ) : TopologicalSpace.Opens Space :=
  ⟨base ⁻¹' arc t₀, (arc t₀).isOpen.preimage contMDiff_base.continuous⟩

/-- The circle times the plane over an arc of the band is the product with an interval. -/
def flattenTrivialisation (t₀ : ℝ) :
    (⟨flatten ⁻¹' (base ⁻¹' arc t₀),
      ((arc t₀).isOpen.preimage contMDiff_base.continuous).preimage contMDiff_flatten.continuous⟩ :
        TopologicalSpace.Opens (Circle × ℂ))
      ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 2).prod 𝓘(ℝ)⟯ bandOver t₀ × openUnitInterval where
  toFun x := (⟨flatten x.1, x.2⟩,
    ⟨Real.sigmoid (x.1.2 / crossDir (angle t₀ x.1.1)).im, Real.sigmoid_pos _,
      Real.sigmoid_lt_one _⟩)
  invFun q := ⟨(base q.1.1, q.1.1.val.2 + (logit q.2 : ℂ) * I * crossDir (angle t₀ (base q.1.1))), by
    show base (flatten _) ∈ arc t₀
    rw [base_flatten]
    exact q.1.2⟩
  left_inv x := by
    refine Subtype.ext (Prod.ext (base_flatten _) ?_)
    show (flatten x.1).val.2 + (logit _ : ℂ) * I * crossDir (angle t₀ (base (flatten x.1))) = x.1.2
    rw [base_flatten]
    have hl : logit ⟨Real.sigmoid (x.1.2 / crossDir (angle t₀ x.1.1)).im, Real.sigmoid_pos _,
        Real.sigmoid_lt_one _⟩ = (x.1.2 / crossDir (angle t₀ x.1.1)).im :=
      Real.sigmoid_injective (sigmoid_logit _)
    rw [hl, flatten_eq t₀ x.1, wrap_snd]
    show ((x.1.2 / crossDir (angle t₀ x.1.1)).re : ℂ) * crossDir (angle t₀ x.1.1) + _ = _
    rw [← add_mul, re_add_im, div_mul_cancel₀ _ (crossDir_ne_zero _)]
  right_inv q := by
    have him := im_zeroSection_div t₀ q.1.1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · refine Eq.trans ?_ (flatten_zeroSection q.1.1)
      show flatten (base q.1.1,
        q.1.1.val.2 + (logit q.2 : ℂ) * I * crossDir (angle t₀ (base q.1.1))) = _
      rw [flatten_eq t₀, flatten_eq t₀]
      refine congrArg wrap (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [footCoord, zeroSection, add_div,
        crossDir_ne_zero]
    · show Real.sigmoid ((q.1.1.val.2 + (logit q.2 : ℂ) * I * crossDir (angle t₀ (base q.1.1))) /
        crossDir (angle t₀ (base q.1.1))).im = _
      rw [add_div, add_im, him, mul_div_cancel_right₀ _ (crossDir_ne_zero _)]
      simp [sigmoid_logit]
  contMDiff_toFun := by
    refine ((ContMDiff.subtypeVal_comp_iff _ _).1
      (contMDiff_flatten.comp contMDiff_subtype_val)).prodMk
      ((ContMDiff.subtypeVal_comp_iff _ _).1 fun x => ?_)
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.sigmoid (p.2 / crossDir p.1).im := by
      have hq : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 / crossDir p.1 := by
        simp only [div_eq_mul_inv]
        exact contDiff_snd.mul
          ((contDiff_crossDir.comp contDiff_fst).inv fun p => crossDir_ne_zero _)
      have hi : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.2 / crossDir p.1).im := imCLM.contDiff.comp hq
      exact (contDiff_sigmoid.of_le le_top).comp hi
    have hx : x.1.1 ∈ arc t₀ := base_flatten x.1 ▸ x.2
    exact hd.contMDiff.contMDiffAt.comp x
      ((((contMDiffAt_angle t₀ hx).comp x.1 contMDiff_fst.contMDiffAt).prodMk_space
        contMDiff_snd.contMDiffAt).comp x contMDiff_subtype_val.contMDiffAt)
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff _ _).1 fun q => ?_
    have hv : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 2) ∞
        (fun q : bandOver t₀ × openUnitInterval => (q.1 : Space)) :=
      contMDiff_subtype_val.comp contMDiff_fst
    have hb : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 1) ∞
        (fun q : bandOver t₀ × openUnitInterval => base (q.1 : Space)) := contMDiff_base.comp hv
    have hw : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
        (fun q : bandOver t₀ × openUnitInterval => (q.1 : Space).val.2) :=
      contMDiff_snd_val.comp hv
    have hl : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : bandOver t₀ × openUnitInterval => logit q.2) := contMDiff_logit.comp contMDiff_snd
    have ha : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : bandOver t₀ × openUnitInterval => angle t₀ (base (q.1 : Space))) q :=
      ContMDiffAt.comp (g := angle t₀)
        (f := fun q : bandOver t₀ × openUnitInterval => base (q.1 : Space)) q
        (contMDiffAt_angle t₀ q.1.2) hb.contMDiffAt
    have hd : ContDiff ℝ ∞ fun p : ℂ × ℝ × ℝ => p.1 + (p.2.1 : ℂ) * I * crossDir p.2.2 :=
      contDiff_fst.add (((ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        contDiff_const).mul (contDiff_crossDir.comp (contDiff_snd.comp contDiff_snd)))
    exact hb.contMDiffAt.prodMk (hd.contMDiff.contMDiffAt.comp q
      (hw.contMDiffAt.prodMk_space (hl.contMDiffAt.prodMk_space ha)))

/-- The circle times the plane is an interval bundle over the band, with the band as zero
section. -/
theorem isIntervalBundle_flatten :
    IsIntervalBundleWithZeroSection (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℂ)) flatten zeroSection := by
  refine ⟨contMDiff_flatten, contMDiff_zeroSection, flatten_zeroSection, fun b =>
    ⟨⟨base ⁻¹' arc (angle 0 (base b)), (arc _).isOpen.preimage contMDiff_base.continuous⟩,
      flattenTrivialisation (angle 0 (base b)), base_mem_arc _, fun _ => rfl, fun y hy => ?_⟩⟩
  refine Prod.ext (Subtype.ext (flatten_zeroSection _)) (Subtype.ext ?_)
  show Real.sigmoid _ = 1 / 2
  rw [show ((zeroSection y.1).2 / crossDir (angle (angle 0 (base b)) (zeroSection y.1).1)).im = 0
    from im_zeroSection_div _ y.1, Real.sigmoid_zero]
  norm_num

end Canon.MobiusBand

end
