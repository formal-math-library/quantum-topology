/-
A twist of the three-torus over the exterior of the great circle.
-/
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Collapse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Sutured.Models.EuclideanTorusClosure

/-!
# A twist of the three-torus over the exterior of the great circle

The three-torus is a closure of the exterior of the great circle, with an annulus as auxiliary
surface.  Turning the annulus once round from one boundary circle to the other gives a
diffeomorphism of the torus that is the identity on the exterior.  The longitude, which is dual to
the hemisphere capped off by a straight strip, goes to a map that is not homotopic to it: the dual
of the hemisphere capped off by a strip that winds once round the annulus.

## Main definitions and results

* `Sutured.EuclideanTorus.twist`: the diffeomorphism.
* `Sutured.EuclideanTorus.not_homotopic_twist`: it does not keep the class of the longitude.
-/

open scoped Manifold ContDiff
open Set Topology Module

noncomputable section

namespace Sutured.EuclideanTorus

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The map of degree one of the circle that is constant where the real part is not negative. -/
def halfTurn (b : Circle) : Circle where
  val := -GaugeAnalysis.collapse 1 (-b)
  property := mem_sphere_zero_iff_norm.2 <| by
    rw [norm_neg]
    exact GaugeAnalysis.norm_collapse one_pos le_rfl (by rw [norm_neg, Circle.norm_coe])

theorem halfTurn_of_nonneg {b : Circle} (hb : 0 ≤ (b : ℂ).re) : halfTurn b = 1 :=
  Circle.ext <| by
    show -GaugeAnalysis.collapse 1 (-b) = 1
    rw [GaugeAnalysis.collapse_of_re_le one_pos (by rw [Complex.neg_re]; linarith), neg_neg]

theorem contMDiff_halfTurn : ContMDiff (𝓡 1) (𝓡 1) ∞ halfTurn := by
  refine ContMDiff.codRestrict_sphere (n := 1) (fun b => ?_) _
  have h := (GaugeAnalysis.contDiffAt_collapse (δ := 1) one_pos le_rfl (z := -(b : ℂ))
    (by rw [norm_neg, Circle.norm_coe])).comp (b : ℂ) contDiff_neg.contDiffAt
  exact h.neg.comp_contMDiffAt (SolidTorus.contMDiff_circle_coe b)

/-- The three-torus turned in its last coordinate by a function of the second one. -/
def shear (w : Circle → Circle) (y : SolidTorus.Torus3) : SolidTorus.Torus3 :=
  SolidTorus.mk3 ((SolidTorus.coord3 y).1, (SolidTorus.coord3 y).2.1,
    (SolidTorus.coord3 y).2.2 * w (SolidTorus.coord3 y).2.1)

theorem contMDiff_shear {w : Circle → Circle} (hw : ContMDiff (𝓡 1) (𝓡 1) ∞ w) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (shear w) := by
  have h1 : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ fun y => (SolidTorus.coord3 y).2.1 :=
    contMDiff_fst.comp (contMDiff_snd.comp SolidTorus.contMDiff_coord3)
  have h2 : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ fun y => (SolidTorus.coord3 y).2.2 :=
    contMDiff_snd.comp (contMDiff_snd.comp SolidTorus.contMDiff_coord3)
  exact SolidTorus.contMDiff_mk3.comp ((contMDiff_fst.comp SolidTorus.contMDiff_coord3).prodMk
    (h1.prodMk (h2.mul (hw.comp h1))))

/-- The twist of the three-torus along the vertical torus in the middle of the attached piece. -/
def twist : Torus ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Torus :=
  toTorus.symm.trans <| Diffeomorph.trans
    { toFun := shear halfTurn
      invFun := shear fun b => (halfTurn b)⁻¹
      left_inv := fun y => by simp [shear]
      right_inv := fun y => by simp [shear]
      contMDiff_toFun := contMDiff_shear contMDiff_halfTurn
      contMDiff_invFun := contMDiff_shear contMDiff_halfTurn.inv } toTorus

theorem twist_apply (y : SolidTorus.Torus3) : twist (toTorus y) = toTorus (shear halfTurn y) :=
  congrArg (fun z => toTorus (shear halfTurn z)) (toTorus.symm_apply_apply y)

/-- It is the identity on the exterior. -/
theorem twist_inclM (x : SolidTorus) : twist (torusClosure.inclM x) = torusClosure.inclM x := by
  refine (twist_apply _).trans (congrArg toTorus ?_)
  show shear halfTurn (SolidTorus.inclM x) = SolidTorus.inclM x
  unfold shear SolidTorus.inclM
  rw [SolidTorus.coord3_mk3, halfTurn_of_nonneg, mul_one]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  obtain ⟨h1, h2⟩ := abs_le.1 (SolidTorus.abs_width_le x)
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- The annulus turned by a full turn from one boundary circle to the other. -/
def annulusTwist : Circle × unitInterval ≃ₜ Circle × unitInterval where
  toFun p := (p.1 * halfTurn (Circle.exp (Real.pi / 2 * (1 + 2 * (p.2 : ℝ)))), p.2)
  invFun p := (p.1 * (halfTurn (Circle.exp (Real.pi / 2 * (1 + 2 * (p.2 : ℝ)))))⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    have := contMDiff_halfTurn.continuous
    fun_prop
  continuous_invFun := by
    have := contMDiff_halfTurn.continuous
    fun_prop

theorem twist_inclT (t : Icc (-1 : ℝ) 1) (p : Circle × unitInterval) :
    twist (torusClosure.inclT (t, p)) = torusClosure.inclT (t, annulusTwist p) := by
  refine (twist_apply _).trans (congrArg toTorus ?_)
  show shear halfTurn (SolidTorus.inclT (t, p)) = SolidTorus.inclT (t, annulusTwist p)
  unfold shear SolidTorus.inclT
  rw [SolidTorus.coord3_mk3]
  rfl

/-- The twist does not keep the class of the longitude. -/
theorem not_homotopic_twist : ¬ ∃ f : Torus → ℝ, Continuous f ∧
    ∀ y, longitudeDual (twist y) = longitudeDual y * Complex.exp (f y * Complex.I) := by
  rintro ⟨f, hf, h⟩
  set c : ℝ → SolidTorus.Torus3 := fun s =>
    SolidTorus.mk3 (1, Circle.exp (2 * Real.pi * s + Real.pi), 1) with hc
  have hcc : Continuous c := SolidTorus.contMDiff_mk3.continuous.comp
    (continuous_const.prodMk ((Circle.exp.continuous.comp (by fun_prop)).prodMk continuous_const))
  have hper : c 1 = c 0 := congrArg (fun b => SolidTorus.mk3 (1, b, 1))
    (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
  have key := GaugeAnalysis.add_one_of_collapse_eq_exp one_pos le_rfl
    (φ := fun s => (f (toTorus (c s)) + Real.pi) / (2 * Real.pi))
    (((hf.comp (toTorus.continuous.comp hcc)).add continuous_const).div_const _) (fun s => ?_) 0
  · simp only [zero_add, hper] at key
    linarith
  · have e := h (toTorus (c s))
    rw [twist_apply] at e
    change ((SolidTorus.coord3 (toTorus.symm (toTorus (shear halfTurn (c s))))).2.2 : ℂ) =
      ((SolidTorus.coord3 (toTorus.symm (toTorus (c s)))).2.2 : ℂ) * _ at e
    rw [toTorus.symm_apply_apply, toTorus.symm_apply_apply, shear, SolidTorus.coord3_mk3, hc,
      SolidTorus.coord3_mk3, one_mul, Circle.coe_one, one_mul] at e
    change -GaugeAnalysis.collapse 1 (-(Circle.exp (2 * Real.pi * s + Real.pi) : ℂ)) = _ at e
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      mul_neg_one, neg_neg, neg_eq_iff_eq_neg] at e
    rw [e, mul_div_cancel₀ _ (by positivity), Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg_one]

/-- The twist preserves every orientation, as it is the identity on an open set. -/
theorem preserves_twist (o : Manifold.Orientation (𝓡 3) Torus) : o.Preserves o twist := by
  have hs : Function.Surjective (toTorus ∘ SolidTorus.mk3) :=
    toTorus.surjective.comp fun y => ⟨_, SolidTorus.mk3_coord3 y⟩
  have hU : IsPreconnected (univ : Set Torus) := by
    rw [← hs.range_eq]
    exact isPreconnected_range (toTorus.continuous.comp SolidTorus.contMDiff_mk3.continuous)
  have hc : Continuous fun y => ((SolidTorus.coord3 (toTorus.symm y)).2.1 : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_fst.comp
      (continuous_snd.comp (SolidTorus.contMDiff_coord3.continuous.comp toTorus.symm.continuous))))
  have h1 : id =ᶠ[𝓝 (toTorus (SolidTorus.mk3 1))] twist := by
    filter_upwards [hc.continuousAt.eventually_mem (Ioi_mem_nhds (a := 0) (by simp))] with y hy
    obtain ⟨y, rfl⟩ : ∃ z, toTorus z = y := ⟨_, toTorus.apply_symm_apply y⟩
    rw [mem_Ioi, toTorus.symm_apply_apply] at hy
    rw [twist_apply, shear, halfTurn_of_nonneg hy.le, mul_one]
    exact congrArg toTorus (SolidTorus.mk3_coord3 y).symm
  exact fun x => ((o.preservesAt_id _).congr_of_eventuallyEq h1)
    |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) ENat.LEInfty.out hU
      (fun y _ => twist.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)

end Sutured.EuclideanTorus
