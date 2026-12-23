import Canon.Other.Proofs.Lemmas.Manifold.MobiusBand
import Canon.Other.Proofs.Skein.CurveLift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.IntermediateValue

/-!
# The open Möbius band as an interval bundle over the circle

The band is locally the circle times an interval, with its core at the middle height, and it is
no product.
-/

noncomputable section

open Complex Set
open scoped Manifold ContDiff Real

namespace Canon.MobiusBand

/-- The base point of a point of the band. -/
def base (p : Space) : Circle := ⟨p.val.1, by
  obtain ⟨_, v, rfl⟩ := p
  simp [Submonoid.unitSphere, wrapAmbient, Complex.norm_exp]⟩

/-- The angle of a point of the circle, in full turns near `t₀`. -/
def angle (t₀ : ℝ) (z : Circle) : ℝ :=
  t₀ + arg ((z : ℂ) * exp ((-(2 * π * t₀) : ℝ) * I)) / (2 * π)

/-- The circle without the point opposite to `t₀`. -/
def arc (t₀ : ℝ) : TopologicalSpace.Opens Circle :=
  ⟨{z | (z : ℂ) * exp ((-(2 * π * t₀) : ℝ) * I) ∈ slitPlane},
    isOpen_slitPlane.preimage (by fun_prop)⟩

theorem exp_angle (t₀ : ℝ) (z : Circle) : Circle.exp (2 * π * angle t₀ z) = z := by
  refine Circle.ext ?_
  rw [Circle.coe_exp]
  set w := (z : ℂ) * exp ((-(2 * π * t₀) : ℝ) * I) with hw
  have h1 : ‖w‖ = 1 := by rw [hw, norm_mul, Circle.norm_coe, norm_exp_ofReal_mul_I, one_mul]
  have h2 : exp ((arg w : ℝ) * I) = w := by
    have := norm_mul_exp_arg_mul_I w
    rwa [h1, ofReal_one, one_mul] at this
  rw [show ((2 * π * angle t₀ z : ℝ) : ℂ) * I = (2 * π * t₀ : ℝ) * I + (arg w : ℝ) * I by
    rw [angle, ← hw]
    push_cast
    field_simp, exp_add, h2, hw, mul_comm, mul_assoc, ← exp_add]
  simp

theorem base_wrap (v : EuclideanSpace ℝ (Fin 2)) : base (wrap v) = Circle.exp (2 * π * v 0) :=
  Circle.ext (Circle.coe_exp _).symm

theorem contMDiff_wrap : ContMDiff (𝓡 2) (𝓡 2) ∞ wrap := fun v => by
  have h : (chart (v 0)).symm ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Space :=
    IsManifold.subset_maximalAtlas (mem_range_self _)
  exact (contMDiffOn_symm_of_mem_maximalAtlas h).contMDiffAt
    ((chart (v 0)).open_source.mem_nhds (by simp [chart]))

theorem contMDiffAt_chart_symm (t₀ : ℝ) {p : Space} (hp : base p ∈ arc t₀) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chart t₀).symm p := by
  have h : (chart t₀).symm ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Space :=
    IsManifold.subset_maximalAtlas (mem_range_self _)
  exact (contMDiffOn_of_mem_maximalAtlas h).contMDiffAt ((chart t₀).open_target.mem_nhds hp)

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v i :=
  contDiff_euclidean.1 contDiff_id i

theorem contMDiff_base : ContMDiff (𝓡 2) (𝓡 1) ∞ base := fun p => by
  set t := angle 0 (base p) with ht
  have hp : base p ∈ arc t := by
    have h := congrArg (fun z : Circle => (z : ℂ)) (exp_angle 0 (base p))
    show (base p : ℂ) * exp _ ∈ slitPlane
    rw [← h, Circle.coe_exp, ← exp_add]
    simp [← ht]
  refine (((contMDiff_circleExp.comp (contDiff_const.mul (contDiff_coord 0)).contMDiff)
    |>.contMDiffAt).comp p (contMDiffAt_chart_symm t hp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => (exp_angle t (base q)).symm)

theorem contMDiffAt_angle (t₀ : ℝ) {z : Circle} (hz : z ∈ arc t₀) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ (angle t₀) z := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hc : ContDiffAt ℝ ∞ (fun w : ℂ =>
      t₀ + (log (w * exp ((-(2 * π * t₀) : ℝ) * I))).im / (2 * π)) (z : ℂ) := by
    refine contDiffAt_const.add (ContDiffAt.div_const ?_ _)
    exact imCLM.contDiff.contDiffAt.comp (z : ℂ)
      (((contDiffAt_log hz).restrict_scalars ℝ).comp (z : ℂ) (contDiffAt_id.mul contDiffAt_const))
  let v : Circle → ℂ := Subtype.val
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ v := contMDiff_coe_sphere
  refine (hc.contMDiffAt.comp z (hv z)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => ?_)
  show angle t₀ w = t₀ + (log ((w : ℂ) * _)).im / (2 * π)
  rw [log_im]
  rfl

/-- The inverse of the sigmoid on the interval. -/
def logit (u : openUnitInterval) : ℝ := Real.log ((u : ℝ) / (1 - u))

theorem sigmoid_logit (u : openUnitInterval) : Real.sigmoid (logit u) = u := by
  obtain ⟨u, h0, h1⟩ := u
  have : (0 : ℝ) < 1 - u := sub_pos.2 h1
  rw [Real.sigmoid_def, logit, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  ring

theorem contMDiff_logit : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ logit := fun u => by
  obtain ⟨h0, h1⟩ := u.2
  have hne : (1 : ℝ) - u ≠ 0 := (sub_pos.2 h1).ne'
  exact ((Real.contDiffAt_log.2 (div_ne_zero h0.ne' hne)).comp (u : ℝ)
    (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) hne)).contMDiffAt.comp u
      contMDiff_subtype_val.contMDiffAt

/-- The band over an arc is the arc times the interval. -/
def trivialisation (t₀ : ℝ) :
    (⟨base ⁻¹' arc t₀, (arc t₀).isOpen.preimage contMDiff_base.continuous⟩ :
        TopologicalSpace.Opens Space)
      ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod 𝓘(ℝ)⟯ arc t₀ × openUnitInterval where
  toFun x := (⟨base x.1, x.2⟩,
    ⟨Real.sigmoid ((chart t₀).symm x.1 1), Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)
  invFun q := ⟨wrap !₂[angle t₀ q.1, logit q.2], by
    show base _ ∈ arc t₀
    rw [base_wrap]
    simp [exp_angle]⟩
  left_inv x := by
    refine Subtype.ext ?_
    have h : !₂[angle t₀ (base x.1), logit ⟨Real.sigmoid ((chart t₀).symm x.1 1),
        Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩] = (chart t₀).symm x.1 := by
      refine PiLp.ext fun i => ?_
      fin_cases i
      · rfl
      · exact Real.sigmoid_injective (sigmoid_logit _)
    exact (congrArg wrap h).trans ((chart t₀).right_inv x.2)
  right_inv q := by
    have hv : !₂[angle t₀ q.1, logit q.2] ∈ (chart t₀).source := by
      have h2 := lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.1 q.1.2).1
      have h1 := neg_pi_lt_arg ((q.1.1 : ℂ) * exp ((-(2 * π * t₀) : ℝ) * I))
      show _ ∈ Ioo _ _
      simp only [angle, Matrix.cons_val_zero, add_sub_cancel_left]
      constructor
      · rw [lt_div_iff₀ (by positivity)]; linarith
      · rw [div_lt_iff₀ (by positivity)]; linarith
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show base (wrap _) = _
      rw [base_wrap]
      simp [exp_angle]
    · show Real.sigmoid ((chart t₀).symm (chart t₀ !₂[angle t₀ q.1, logit q.2]) 1) = _
      rw [(chart t₀).left_inv hv]
      simp [sigmoid_logit]
  contMDiff_toFun := by
    refine ((ContMDiff.subtypeVal_comp_iff _ _).1
      (contMDiff_base.comp contMDiff_subtype_val)).prodMk
      ((ContMDiff.subtypeVal_comp_iff _ _).1 fun x => ?_)
    exact (((contDiff_sigmoid.of_le le_top).comp (contDiff_coord 1)).contMDiff.contMDiffAt).comp x
      ((contMDiffAt_chart_symm t₀ x.2).comp x contMDiff_subtype_val.contMDiffAt)
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff _ _).1 fun q => ?_
    have hp : ContDiff ℝ ∞ fun a : ℝ × ℝ => (!₂[a.1, a.2] : EuclideanSpace ℝ (Fin 2)) := by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    exact contMDiff_wrap.contMDiffAt.comp q (hp.contMDiff.contMDiffAt.comp q
      (((contMDiffAt_angle t₀ q.1.2).comp q
        (contMDiff_subtype_val.comp contMDiff_fst).contMDiffAt).prodMk_space
          (contMDiff_logit.comp contMDiff_snd).contMDiffAt))

/-- The core of the band. -/
def core (z : Circle) : Space :=
  ⟨((z : ℂ), 0), !₂[angle 0 z, 0], by
    refine Prod.ext ?_ (by simp [wrapAmbient])
    show exp _ = (z : ℂ)
    rw [← Circle.coe_exp]
    simp [exp_angle]⟩

theorem core_eq_wrap (t₀ : ℝ) (z : Circle) : core z = wrap !₂[angle t₀ z, 0] := by
  refine Subtype.ext (Prod.ext ?_ (by simp [wrap, wrapAmbient, core, Set.rangeFactorization]))
  show (z : ℂ) = exp _
  rw [← Circle.coe_exp]
  simp [exp_angle]

theorem base_core (z : Circle) : base (core z) = z := rfl

theorem contMDiff_core : ContMDiff (𝓡 1) (𝓡 2) ∞ core := fun z => by
  set t := angle 0 z with ht
  have hz : z ∈ arc t := by
    have h := congrArg (fun z : Circle => (z : ℂ)) (exp_angle 0 z)
    show (z : ℂ) * exp _ ∈ slitPlane
    rw [← h, Circle.coe_exp, ← exp_add]
    simp [← ht]
  have hp : ContDiff ℝ ∞ fun a : ℝ => (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact ((contMDiff_wrap.comp hp.contMDiff).contMDiffAt.comp z (contMDiffAt_angle t hz))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall (core_eq_wrap t))

theorem trivialisation_core (t₀ : ℝ) (z : arc t₀) (hz : base (core z) ∈ arc t₀) :
    trivialisation t₀ ⟨core z, hz⟩ = (z, middleHeight) := by
  refine Prod.ext (Subtype.ext (base_core _)) (Subtype.ext ?_)
  show Real.sigmoid ((chart t₀).symm (core z) 1) = 1 / 2
  have : (chart t₀).symm (core z) 1 = 0 := by
    show ((0 : ℂ) * _).re = 0
    simp
  rw [this, Real.sigmoid_zero]
  norm_num

theorem base_mem_arc (b : Circle) : b ∈ arc (angle 0 b) := by
  have h := congrArg (fun z : Circle => (z : ℂ)) (exp_angle 0 b)
  show (b : ℂ) * exp _ ∈ slitPlane
  rw [← h, Circle.coe_exp, ← exp_add]
  simp

/-- The band is no product of the circle and an interval, even topologically. -/

theorem not_trivial (e : Space ≃ₜ Circle × openUnitInterval) (he : ∀ p, (e p).1 = base p) :
    ¬∀ z, e (core z) = (z, middleHeight) := fun hmid => by
  set h : ℝ → ℝ → ℝ := fun t s => ((e (wrap !₂[t, s])).2 : ℝ) - 1 / 2 with hh
  have hc : Continuous fun a : ℝ × ℝ => h a.1 a.2 := by
    have : Continuous fun a : ℝ × ℝ => wrap !₂[a.1, a.2] :=
      continuous_wrap.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop))
    exact (continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp this))).sub
      continuous_const
  have hinj : ∀ t s s', h t s = h t s' → s = s' := fun t s s' hs => by
    have h2 : ((e (wrap !₂[t, s])).2 : ℝ) = (e (wrap !₂[t, s'])).2 := by
      simpa [hh] using hs
    have h3 : (e (wrap !₂[t, s])).2 = (e (wrap !₂[t, s'])).2 := Subtype.coe_injective h2
    have h1 : (e (wrap !₂[t, s])).1 = (e (wrap !₂[t, s'])).1 := by
      rw [he, he, base_wrap, base_wrap]
      simp
    have hw : wrap !₂[t, s] = wrap !₂[t, s'] := e.injective (Prod.ext h1 h3)
    have := congrArg (fun p : Space => p.val.2) hw
    simpa [wrap, wrapAmbient, Set.rangeFactorization, exp_ne_zero] using this
  have hzero : ∀ t, h t 0 = 0 := fun t => by
    have : wrap !₂[t, 0] = core (Circle.exp (2 * π * t)) :=
      Subtype.ext (Prod.ext (Circle.coe_exp _).symm (by
        simp [wrap, wrapAmbient, core, Set.rangeFactorization]))
    simp [hh, this, hmid, middleHeight]
  have hne : ∀ t, h t 1 ≠ 0 := fun t ht => one_ne_zero (hinj t 1 0 (ht.trans (hzero t).symm))
  have hflip : h 1 1 = h 0 (-1) := by
    have := wrap_deck !₂[(0 : ℝ), -1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add,
      neg_neg] at this
    simp only [hh, this]
  have hcts : Continuous fun t : ℝ => h t 1 :=
    Continuous.comp (g := fun a : ℝ × ℝ => h a.1 a.2) (f := fun t : ℝ => (t, (1 : ℝ))) hc
      (continuous_id.prodMk continuous_const)
  have hfib : Continuous fun s : ℝ => h 0 s :=
    Continuous.comp (g := fun a : ℝ × ℝ => h a.1 a.2) (f := fun s : ℝ => ((0 : ℝ), s)) hc
      (continuous_const.prodMk continuous_id)
  rcases hfib.strictMono_of_inj (hinj 0) with hm | hm
  · have h1 := hm (show (-1 : ℝ) < 0 by norm_num)
    have h2 := hm (show (0 : ℝ) < 1 by norm_num)
    simp only [hzero] at h1 h2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hcts.continuousOn
      ⟨(hflip ▸ h1).le, h2.le⟩
    exact hne t ht
  · have h1 := hm (show (-1 : ℝ) < 0 by norm_num)
    have h2 := hm (show (0 : ℝ) < 1 by norm_num)
    simp only [hzero] at h1 h2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hcts.continuousOn
      ⟨h2.le, (hflip ▸ h1).le⟩
    exact hne t ht

end Canon.MobiusBand

end
