import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold.Models.ClosedBallOutward
import Canon.Lemmas.Manifold.SphereTangent
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Surface.Curve

/-!
# The ball with one suture

The band round the equator of the closed 3-ball, the two caps it leaves, the identification of the
ball with the drum over the upper cap, and a map to the circle dual to the two caps.

## Main definitions

* `Sutured.Test.band`, `Sutured.Test.cap`: the band and the caps.
* `Sutured.Test.capProdEquiv`: the ball as the product of the upper cap and an interval.
* `Sutured.Test.turnMap`, `Sutured.Test.twoDiscs`: the circle-valued map and one of its fibres.
-/

namespace Sutured.Test

open scoped Manifold ContDiff RealInnerProductSpace
open Module Set Manifold Topology

noncomputable section

attribute [local instance] finrank_real_complex_fact'

/-- The point `(Re z, Im z, t) / √(1 + t²)` of the unit sphere. -/
def bandPoint (p : Circle × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 + p.2 ^ 2))⁻¹ • !₂[(p.1 : ℂ).re, (p.1 : ℂ).im, p.2]

theorem norm_bandPoint (p : Circle × ℝ) : ‖bandPoint p‖ = 1 := by
  have h : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1 := by
    have := Circle.norm_coe p.1
    rw [← Complex.sq_norm_sub_sq_re, this]; ring
  have hpos : 0 < Real.sqrt (1 + p.2 ^ 2) := by positivity
  rw [bandPoint, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
  have : ‖(!₂[(p.1 : ℂ).re, (p.1 : ℂ).im, p.2] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (1 + p.2 ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three]
    linarith
  rw [this, inv_mul_cancel₀ hpos.ne']

theorem contMDiff_circleCoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
  contMDiff_coe_sphere

theorem contMDiff_bandPoint :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ bandPoint := by
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞
      fun p : Circle × ℝ => ((p.1 : ℂ), p.2) :=
    (contMDiff_circleCoe.comp contMDiff_fst).prodMk_space contMDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ =>
      (Real.sqrt (1 + q.2 ^ 2))⁻¹ • (!₂[q.1.re, q.1.im, q.2] : EuclideanSpace ℝ (Fin 3)) := by
    refine ContDiff.smul (f := fun q : ℂ × ℝ => (Real.sqrt (1 + q.2 ^ 2))⁻¹)
      (g := fun q : ℂ × ℝ => (!₂[q.1.re, q.1.im, q.2] : EuclideanSpace ℝ (Fin 3))) ?_ ?_
    · exact ((contDiff_const.add (contDiff_snd.pow 2)).sqrt
        (fun q => by positivity)).inv fun q => by positivity
    · rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact Complex.reCLM.contDiff.comp contDiff_fst
      · exact Complex.imCLM.contDiff.comp contDiff_fst
      · exact contDiff_snd
  exact h2.comp_contMDiff h1

/-- The band around the equator of the closed ball. -/
def band (p : Circle × ℝ) : ClosedBall 3 :=
  ClosedBall.mk (bandPoint p) (norm_bandPoint p).le

theorem bandPoint_apply_two (p : Circle × ℝ) :
    bandPoint p 2 = p.2 / Real.sqrt (1 + p.2 ^ 2) := by
  simp [bandPoint, div_eq_inv_mul]

theorem strictMono_heightFun : StrictMono fun t : ℝ => t / Real.sqrt (1 + t ^ 2) := by
  intro a b h
  have ha : 0 < Real.sqrt (1 + a ^ 2) := by positivity
  have hb : 0 < Real.sqrt (1 + b ^ 2) := by positivity
  have h1 : ∀ t : ℝ, t / Real.sqrt (1 + t ^ 2) = Real.sin (Real.arctan t) := fun t => by
    rw [Real.sin_arctan]
  simp only [h1]
  exact Real.strictMonoOn_sin
    (Ioo_subset_Icc_self ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩)
    (Ioo_subset_Icc_self ⟨Real.neg_pi_div_two_lt_arctan b, Real.arctan_lt_pi_div_two b⟩)
    (Real.arctan_strictMono h)

theorem heightFun_one : (1 : ℝ) / Real.sqrt (1 + 1 ^ 2) = (Real.sqrt 2)⁻¹ := by norm_num

theorem band_injective : Function.Injective band := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  have hv : bandPoint (z, t) = bandPoint (z', t') := congrArg ClosedBall.val h
  have ht : t = t' := strictMono_heightFun.injective (by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hv
    simpa [bandPoint_apply_two] using this)
  subst ht
  have hpos : (Real.sqrt (1 + t ^ 2))⁻¹ ≠ 0 := by positivity
  have h0 := smul_right_injective _ hpos hv
  have hre := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have him := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  simp at hre him
  exact Prod.ext (Circle.ext (Complex.ext hre him)) rfl

/-- A left inverse of the band: the longitude and the tangent of the latitude. -/
def bandInv (v : ClosedBall 3) : ℂ × ℝ :=
  let r := Real.sqrt (v.val 0 ^ 2 + v.val 1 ^ 2)
  (⟨v.val 0 / r, v.val 1 / r⟩, v.val 2 / r)

theorem bandInv_band (p : Circle × ℝ) : bandInv (band p) = ((p.1 : ℂ), p.2) := by
  have hpos : 0 < Real.sqrt (1 + p.2 ^ 2) := by positivity
  have h : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
  have hr : Real.sqrt ((band p).val 0 ^ 2 + (band p).val 1 ^ 2) =
      (Real.sqrt (1 + p.2 ^ 2))⁻¹ := by
    have e : (band p).val 0 ^ 2 + (band p).val 1 ^ 2 = ((Real.sqrt (1 + p.2 ^ 2))⁻¹) ^ 2 := by
      simp [band, bandPoint]
      rw [mul_pow, mul_pow, ← mul_add, h, mul_one]
      ring
    rw [e, Real.sqrt_sq (by positivity)]
  simp only [bandInv, hr]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [band, bandPoint] <;> field_simp

theorem continuousOn_bandInv : ContinuousOn bandInv
    {v : ClosedBall 3 | v.val 0 ^ 2 + v.val 1 ^ 2 ≠ 0} := by
  have hc : ∀ i, Continuous fun v : ClosedBall 3 => v.val i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val
  have hr : ∀ v : ClosedBall 3, v.val 0 ^ 2 + v.val 1 ^ 2 ≠ 0 →
      Real.sqrt (v.val 0 ^ 2 + v.val 1 ^ 2) ≠ 0 := fun v hv =>
    (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hv))).ne'
  have hsq : Continuous fun v : ClosedBall 3 => Real.sqrt (v.val 0 ^ 2 + v.val 1 ^ 2) :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt
  refine ContinuousOn.prodMk ?_ ((hc 2).continuousOn.div hsq.continuousOn hr)
  have e : (fun v : ClosedBall 3 => (bandInv v).1) = fun v => Complex.equivRealProdCLM.symm
      (v.val 0 / Real.sqrt (v.val 0 ^ 2 + v.val 1 ^ 2),
        v.val 1 / Real.sqrt (v.val 0 ^ 2 + v.val 1 ^ 2)) := by
    funext v; apply Complex.ext <;> simp [bandInv]
  exact e ▸ Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    (((hc 0).continuousOn.div hsq.continuousOn hr).prodMk
      ((hc 1).continuousOn.div hsq.continuousOn hr))

theorem band_isEmbedding : Topology.IsEmbedding band := by
  have hc : Continuous band := Continuous.subtype_mk contMDiff_bandPoint.continuous _
  have hmem : ∀ p, band p ∈ {v : ClosedBall 3 | v.val 0 ^ 2 + v.val 1 ^ 2 ≠ 0} := fun p => by
    intro h
    have := bandInv_band p
    simp [bandInv, h] at this
    exact Circle.coe_ne_zero p.1 (this.1.symm.trans (by apply Complex.ext <;> simp))
  have hlift : Topology.IsEmbedding (Set.codRestrict band _ hmem) := by
    refine Topology.IsEmbedding.of_comp
      (g := fun v : {v : ClosedBall 3 // v.val 0 ^ 2 + v.val 1 ^ 2 ≠ 0} => bandInv v.1)
      (hc.subtype_mk _) continuousOn_bandInv.domRestrict ?_
    have : ((fun v : {v : ClosedBall 3 // v.val 0 ^ 2 + v.val 1 ^ 2 ≠ 0} => bandInv v.1) ∘
        Set.codRestrict band _ hmem) = fun p : Circle × ℝ => ((p.1 : ℂ), p.2) :=
      funext fun p => bandInv_band p
    exact this ▸ Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id
  exact Topology.IsEmbedding.subtypeVal.comp hlift

theorem contMDiff_band : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ band :=
  ClosedBall.contMDiff_mk contMDiff_bandPoint fun p => (norm_bandPoint p).le

theorem hasDerivAt_euclidean {f : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    {s₀ : ℝ} (h : ∀ i, HasDerivAt (fun s => f s i) (w i) s₀) : HasDerivAt f w s₀ := by
  have h1 : HasDerivAt (fun s i => f s i) (fun i => w i) s₀ := hasDerivAt_pi.2 h
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s₀ h1

theorem hasDerivAt_sqrt_inv (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹)
      (-(t * (Real.sqrt (1 + t ^ 2))⁻¹ ^ 3)) t := by
  have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have hpos : 0 < Real.sqrt (1 + t ^ 2) := by positivity
  have h2 := (h.sqrt (by positivity)).inv hpos.ne'
  refine h2.congr_deriv ?_
  field_simp

/-- The cap above height `1 / √2`. -/
def cap (σ : ℝ) : Set (ClosedBall 3) :=
  {x | ‖x.val‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ σ * x.val 2}

theorem isClosed_cap (σ : ℝ) : IsClosed (cap σ) :=
  (isClosed_eq ClosedBall.continuous_val.norm continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        ClosedBall.continuous_val)))

theorem band_mem_cap_one (p : Circle × ℝ) : band p ∈ cap 1 ↔ 1 ≤ p.2 := by
  have : band p ∈ cap 1 ↔ (Real.sqrt 2)⁻¹ ≤ p.2 / Real.sqrt (1 + p.2 ^ 2) := by
    simp [cap, band, norm_bandPoint, bandPoint_apply_two]
  rw [this, ← heightFun_one]
  exact strictMono_heightFun.le_iff_le

theorem band_mem_cap_neg (p : Circle × ℝ) : band p ∈ cap (-1) ↔ p.2 ≤ -1 := by
  have : band p ∈ cap (-1) ↔
      p.2 / Real.sqrt (1 + p.2 ^ 2) ≤ -1 / Real.sqrt (1 + (-1) ^ 2) := by
    simp [cap, band, norm_bandPoint, bandPoint_apply_two, neg_div, le_neg, one_add_one_eq_two]
  rw [this]
  exact strictMono_heightFun.le_iff_le (a := p.2) (b := -1)

theorem exists_band_eq {x : ClosedBall 3} (hx : ‖x.val‖ = 1)
    (h : |x.val 2| < (Real.sqrt 2)⁻¹) : ∃ p, p.2 ∈ Ioo (-1 : ℝ) 1 ∧ band p = x := by
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq : x.val 2 ^ 2 < 1 / 2 := by
    rw [← h2, ← sq_abs]; exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
  have hs : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
    have := hx; rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at this
    simpa [sq_abs, Real.sqrt_eq_one] using this
  set r := Real.sqrt (x.val 0 ^ 2 + x.val 1 ^ 2) with hr
  have hrr : r ^ 2 = x.val 0 ^ 2 + x.val 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  let w : ℂ := ⟨x.val 0 / r, x.val 1 / r⟩
  have hw : w ∈ Submonoid.unitSphere ℂ := by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, w]
    rw [Complex.norm_eq_sqrt_sq_add_sq, div_pow, div_pow, ← add_div, ← hrr,
      div_self (pow_pos hrpos 2).ne', Real.sqrt_one]
  refine ⟨(⟨w, hw⟩, x.val 2 / r), ?_, ?_⟩
  · rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos hrpos, div_lt_one hrpos]
    exact lt_of_pow_lt_pow_left₀ 2 hrpos.le (by rw [sq_abs, hrr]; linarith)
  · refine ClosedBall.ext ?_
    have hsqrt : Real.sqrt (1 + (x.val 2 / r) ^ 2) = r⁻¹ := by
      rw [show 1 + (x.val 2 / r) ^ 2 = (r⁻¹) ^ 2 by field_simp; linarith,
        Real.sqrt_sq (by positivity)]
    ext i
    fin_cases i <;> simp [band, bandPoint, hsqrt, w] <;> field_simp

theorem sum_sq_of_norm_eq_one {v : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ = 1) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  have := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) v
  simpa [h, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using this.symm

theorem norm_eq_one_of_sum_sq {v : EuclideanSpace ℝ (Fin 3)}
    (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) : ‖v‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, h]

theorem two_mul_inv_sqrt_two_sq : 2 * ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem half_le_sq_of_mem_cap {σ : ℝ} (hσ : σ ^ 2 = 1) {x : ClosedBall 3} (hx : x ∈ cap σ) :
    x.val 0 ^ 2 + x.val 1 ^ 2 ≤ 1 / 2 := by
  have h1 := sum_sq_of_norm_eq_one hx.1
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 ≤ (σ * x.val 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hx.2 2
  rw [mul_pow, hσ] at h2
  linarith [two_mul_inv_sqrt_two_sq]

/-- A cap is a closed disc, by vertical projection. -/
def capDisc (σ : ℝ) (hσ : σ ^ 2 = 1) : cap σ ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun x := ⟨⟨Real.sqrt 2 * x.1.val 0, Real.sqrt 2 * x.1.val 1⟩, by
    rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one]
    have := half_le_sq_of_mem_cap hσ x.2
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]⟩
  invFun w := ⟨ClosedBall.mk !₂[(Real.sqrt 2)⁻¹ * (w.1).re, (Real.sqrt 2)⁻¹ * (w.1).im,
      σ * Real.sqrt (1 - ((w.1).re ^ 2 + (w.1).im ^ 2) / 2)] (by
        have hw := mem_closedBall_zero_iff.1 w.2
        refine (norm_eq_one_of_sum_sq ?_).le
        have : (w.1).re ^ 2 + (w.1).im ^ 2 ≤ 1 := by
          rw [← Real.sqrt_le_one, ← Complex.norm_eq_sqrt_sq_add_sq]; exact hw
        simp
        rw [mul_pow, mul_pow, mul_pow, hσ, Real.sq_sqrt (by linarith), inv_pow, Real.sq_sqrt (by norm_num)]
        ring), by
    have hw := mem_closedBall_zero_iff.1 w.2
    have h1 : (w.1).re ^ 2 + (w.1).im ^ 2 ≤ 1 := by
      rw [← Real.sqrt_le_one, ← Complex.norm_eq_sqrt_sq_add_sq]; exact hw
    refine ⟨norm_eq_one_of_sum_sq ?_, ?_⟩
    · simp
      rw [mul_pow, mul_pow, mul_pow, hσ, Real.sq_sqrt (by linarith), inv_pow, Real.sq_sqrt (by norm_num)]
      ring
    · simp
      rw [← mul_assoc, show σ * σ = 1 by rw [← sq]; exact hσ, one_mul, ← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      linarith⟩
  left_inv x := by
    apply Subtype.ext; apply ClosedBall.ext
    have h1 := sum_sq_of_norm_eq_one x.2.1
    have h0 : 0 ≤ σ * x.1.val 2 := le_trans (by positivity) x.2.2
    ext i
    fin_cases i
    · simp
    · simp
    · simp
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [show 1 - (2 * x.1.val 0 ^ 2 + 2 * x.1.val 1 ^ 2) / 2 = (σ * x.1.val 2) ^ 2 by
        rw [mul_pow, hσ]; linarith, Real.sqrt_sq h0, ← mul_assoc, ← sq, hσ, one_mul]
  right_inv w := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : ∀ i, Continuous fun x : cap σ => x.1.val i := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        ClosedBall.continuous_val).comp continuous_subtype_val
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((hc 0).const_smul (Real.sqrt 2)).prodMk ((hc 1).const_smul (Real.sqrt 2)))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop

/-- Upside-down reflection carries one cap onto the other. -/
theorem nonempty_homeomorph_caps : Nonempty (cap 1 ≃ₜ cap (-1)) :=
  ⟨(capDisc 1 (one_pow 2)).trans (capDisc (-1) (by norm_num)).symm⟩

/-- The distance from the vertical axis. -/
def rho (v : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)

/-- The gauge of the drum with side at distance `1 / √2` from the axis. -/
def drumGauge (v : EuclideanSpace ℝ (Fin 3)) : ℝ := max ‖v‖ (Real.sqrt 2 * rho v)

/-- The radial map from the drum to the ball. -/
def push (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (drumGauge v / ‖v‖) • v

/-- The radial map from the ball to the drum. -/
def pull (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (‖u‖ / drumGauge u) • u

theorem rho_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : rho (c • v) = |c| * rho v := by
  rw [rho, rho, ← Real.sqrt_sq (abs_nonneg c), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp [sq_abs, mul_pow]; ring

theorem drumGauge_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    drumGauge (c • v) = |c| * drumGauge v := by
  rw [drumGauge, drumGauge, rho_smul, norm_smul, Real.norm_eq_abs, mul_max_of_nonneg _ _
    (abs_nonneg c)]
  congr 1; ring

theorem rho_le_norm (v : EuclideanSpace ℝ (Fin 3)) : rho v ≤ ‖v‖ := by
  rw [rho, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_sqrt ?_
  simp [sq_abs]; positivity

theorem norm_le_drumGauge (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ≤ drumGauge v := le_max_left _ _

theorem drumGauge_nonneg (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ drumGauge v :=
  (norm_nonneg v).trans (norm_le_drumGauge v)

theorem drumGauge_le (v : EuclideanSpace ℝ (Fin 3)) : drumGauge v ≤ Real.sqrt 2 * ‖v‖ :=
  max_le (le_mul_of_one_le_left (norm_nonneg v) (Real.one_le_sqrt.2 (by norm_num)))
    (mul_le_mul_of_nonneg_left (rho_le_norm v) (Real.sqrt_nonneg 2))

theorem norm_push (v : EuclideanSpace ℝ (Fin 3)) : ‖push v‖ = drumGauge v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp [push, drumGauge, rho]
  · rw [push, norm_smul, Real.norm_of_nonneg (div_nonneg (drumGauge_nonneg v) (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

theorem pull_push (v : EuclideanSpace ℝ (Fin 3)) : pull (push v) = v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp [push, pull]
  · have h1 : 0 < ‖v‖ := norm_pos_iff.2 h
    have h2 : 0 < drumGauge v := h1.trans_le (norm_le_drumGauge v)
    rw [pull, norm_push, push, drumGauge_smul, abs_of_pos (div_pos h2 h1), smul_smul]
    rw [show drumGauge v / (drumGauge v / ‖v‖ * drumGauge v) * (drumGauge v / ‖v‖) = 1 by
      field_simp, one_smul]

theorem push_pull (u : EuclideanSpace ℝ (Fin 3)) : push (pull u) = u := by
  rcases eq_or_ne u 0 with rfl | h
  · simp [push, pull]
  · have h1 : 0 < ‖u‖ := norm_pos_iff.2 h
    have h2 : 0 < drumGauge u := h1.trans_le (norm_le_drumGauge u)
    rw [push, pull, drumGauge_smul, norm_smul, Real.norm_of_nonneg (div_nonneg h1.le h2.le),
      abs_of_pos (div_pos h1 h2), smul_smul]
    rw [show ‖u‖ / drumGauge u * drumGauge u / (‖u‖ / drumGauge u * ‖u‖) * (‖u‖ / drumGauge u) = 1
      by field_simp, one_smul]

theorem continuous_drumGauge : Continuous drumGauge :=
  continuous_norm.max ((Real.continuous_sqrt.comp (by fun_prop)).const_smul (Real.sqrt 2))

theorem continuous_push : Continuous push := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | h
  · rw [ContinuousAt, show push 0 = 0 by simp [push]]
    refine squeeze_zero_norm (fun w => (norm_push w).trans_le (drumGauge_le w)) ?_
    simpa [Pi.smul_def, smul_eq_mul] using ((continuous_norm (E := EuclideanSpace ℝ (Fin 3))).const_smul
      (Real.sqrt 2)).tendsto' 0 0 (by simp)
  · exact (continuous_drumGauge.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 h)).smul continuousAt_id

/-- The point of the drum over a point of the upper cap at height fraction `s`. -/
def drum (p : cap 1 × Icc (-1 : ℝ) 1) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1.1.val 0, p.1.1.val 1, (p.2 : ℝ) * p.1.1.val 2]

theorem drumGauge_drum_le (p : cap 1 × Icc (-1 : ℝ) 1) : drumGauge (drum p) ≤ 1 := by
  have h1 := sum_sq_of_norm_eq_one p.1.2.1
  have h2 := half_le_sq_of_mem_cap (one_pow 2) p.1.2
  have h3 : (p.2 : ℝ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 p.2.2)
  refine max_le ?_ ?_
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one]
    simp [drum, sq_abs, mul_pow]
    nlinarith [sq_nonneg (p.1.1.val 2)]
  · rw [rho, ← Real.sqrt_mul (by norm_num), Real.sqrt_le_one]
    simp [drum]
    linarith

/-- The top disc over a point of the drum. -/
def footPoint (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, v 1, Real.sqrt (1 - (v 0 ^ 2 + v 1 ^ 2))]

theorem pull_mem_drum {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    ‖pull u‖ ≤ 1 ∧ pull u 0 ^ 2 + pull u 1 ^ 2 ≤ 1 / 2 := by
  rcases eq_or_ne u 0 with rfl | h
  · simp [pull]
  have h1 : 0 < ‖u‖ := norm_pos_iff.2 h
  have h2 : 0 < drumGauge u := h1.trans_le (norm_le_drumGauge u)
  have hg : drumGauge (pull u) ≤ 1 := by
    rw [pull, drumGauge_smul, abs_of_pos (div_pos h1 h2), div_mul_cancel₀ _ h2.ne']
    exact hu
  refine ⟨(norm_le_drumGauge _).trans hg, ?_⟩
  have h3 : Real.sqrt 2 * rho (pull u) ≤ 1 := (le_max_right _ _).trans hg
  rw [rho, ← Real.sqrt_mul (by norm_num), Real.sqrt_le_one] at h3
  linarith

theorem footPoint_mem {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    ‖footPoint (pull u)‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ footPoint (pull u) 2 ∧
      |pull u 2| ≤ footPoint (pull u) 2 := by
  obtain ⟨h1, h2⟩ := pull_mem_drum hu
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one] at h1
  simp [sq_abs] at h1
  refine ⟨norm_eq_one_of_sum_sq ?_, ?_, ?_⟩
  · simp [footPoint]
    rw [Real.sq_sqrt (by linarith)]; ring
  · simp [footPoint]
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by linarith)
  · simp [footPoint]
    exact Real.abs_le_sqrt (by linarith)

instance : CompactSpace (cap 1) := isCompact_iff_compactSpace.1 (isClosed_cap 1).isCompact

/-- The drum over the upper cap is the ball. -/
def capProdEquiv : cap 1 × Icc (-1 : ℝ) 1 ≃ ClosedBall 3 where
  toFun p := ClosedBall.mk (push (drum p)) ((norm_push _).trans_le (drumGauge_drum_le p))
  invFun u := (⟨ClosedBall.mk (footPoint (pull u.val)) (footPoint_mem u.norm_val_le).1.le,
      (footPoint_mem u.norm_val_le).1, by simpa using (footPoint_mem u.norm_val_le).2.1⟩,
    ⟨pull u.val 2 / footPoint (pull u.val) 2, by
      have h := footPoint_mem u.norm_val_le
      have hpos : 0 < footPoint (pull u.val) 2 := lt_of_lt_of_le (by positivity) h.2.1
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hpos, div_le_one hpos]
      exact h.2.2⟩)
  left_inv p := by
    have h1 := sum_sq_of_norm_eq_one p.1.2.1
    have h2 : (Real.sqrt 2)⁻¹ ≤ p.1.1.val 2 := by simpa using p.1.2.2
    have h3 : 0 < p.1.1.val 2 := lt_of_lt_of_le (by positivity) h2
    have hz : Real.sqrt (1 - (p.1.1.val 0 ^ 2 + p.1.1.val 1 ^ 2)) = p.1.1.val 2 := by
      rw [show 1 - (p.1.1.val 0 ^ 2 + p.1.1.val 1 ^ 2) = p.1.1.val 2 ^ 2 by linarith,
        Real.sqrt_sq h3.le]
    refine Prod.ext (Subtype.ext (ClosedBall.ext ?_)) (Subtype.ext ?_)
    · ext i
      fin_cases i <;> simp [pull_push, footPoint, drum, hz]
    · simp [pull_push, footPoint, drum, hz]
      field_simp
  right_inv u := by
    refine ClosedBall.ext ?_
    have h := footPoint_mem u.norm_val_le
    have hpos : 0 < footPoint (pull u.val) 2 := lt_of_lt_of_le (by positivity) h.2.1
    have : drum (⟨ClosedBall.mk (footPoint (pull u.val)) h.1.le, h.1, by simpa using h.2.1⟩,
        ⟨pull u.val 2 / footPoint (pull u.val) 2, by
          rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hpos, div_le_one hpos]
          exact h.2.2⟩) = pull u.val := by
      ext i
      fin_cases i
      · simp [drum, footPoint]
      · simp [drum, footPoint]
      · simp only [drum, ClosedBall.val_mk]
        simp [div_mul_cancel₀ _ hpos.ne']
    show push (drum _) = u.val
    rw [this, push_pull]

theorem continuous_capProdEquiv : Continuous capProdEquiv := by
  refine Continuous.subtype_mk (continuous_push.comp ?_) _
  have hc : ∀ i, Continuous fun p : cap 1 × Icc (-1 : ℝ) 1 => p.1.1.val i := fun i =>
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        ClosedBall.continuous_val).comp continuous_subtype_val).comp continuous_fst
  unfold drum
  fun_prop

theorem push_drum_top (x : cap 1) (h : (1 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    push (drum (x, ⟨1, h⟩)) = x.1.val := by
  have hd : drum (x, ⟨1, h⟩) = x.1.val := by ext i; fin_cases i <;> simp [drum]
  have hn : ‖x.1.val‖ = 1 := x.2.1
  have hg : drumGauge x.1.val = 1 :=
    le_antisymm (hd ▸ drumGauge_drum_le _) (hn.symm.le.trans (norm_le_drumGauge _))
  rw [hd, push, hg, hn, div_one, one_smul]

theorem push_drum_bot (x : cap 1) (h : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    push (drum (x, ⟨-1, h⟩)) = !₂[x.1.val 0, x.1.val 1, -x.1.val 2] := by
  have hd : drum (x, ⟨-1, h⟩) = !₂[x.1.val 0, x.1.val 1, -x.1.val 2] := by
    ext i; fin_cases i <;> simp [drum]
  have hn : ‖(!₂[x.1.val 0, x.1.val 1, -x.1.val 2] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_eq_one_of_sum_sq (by simpa using sum_sq_of_norm_eq_one x.2.1)
  have hg : drumGauge !₂[x.1.val 0, x.1.val 1, -x.1.val 2] = 1 :=
    le_antisymm (hd ▸ drumGauge_drum_le _) (hn.symm.le.trans (norm_le_drumGauge _))
  rw [hd, push, hg, hn, div_one, one_smul]

theorem push_drum_side (x : cap 1) (t : Icc (-1 : ℝ) 1) (hz : x.1.val 2 = (Real.sqrt 2)⁻¹) :
    ‖push (drum (x, t))‖ = 1 ∧ |push (drum (x, t)) 2| ≤ (Real.sqrt 2)⁻¹ := by
  have h1 := sum_sq_of_norm_eq_one x.2.1
  rw [hz] at h1
  have hsq := two_mul_inv_sqrt_two_sq
  have hg : drumGauge (drum (x, t)) = 1 := by
    refine le_antisymm (drumGauge_drum_le _) (le_trans (le_of_eq ?_) (le_max_right _ _))
    rw [rho, ← Real.sqrt_mul (by norm_num), eq_comm, Real.sqrt_eq_one]
    simp [drum]; linarith
  rw [norm_push]
  refine ⟨hg, ?_⟩
  have hn : Real.sqrt ((1 + (t : ℝ) ^ 2) / 2) = ‖drum (x, t)‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    congr 1
    simp [drum, sq_abs, hz, mul_pow]
    linarith
  have hnpos : 0 < ‖drum (x, t)‖ := hn ▸ Real.sqrt_pos.2 (by positivity)
  have h2 : drum (x, t) 2 = t * (Real.sqrt 2)⁻¹ := by simp [drum, hz]
  rw [push, hg, PiLp.smul_apply, smul_eq_mul, h2, one_div, abs_mul, abs_mul,
    abs_of_pos (inv_pos.2 hnpos), abs_of_pos (by positivity : (0:ℝ) < (Real.sqrt 2)⁻¹),
    ← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [inv_mul_le_one₀ hnpos, ← hn]
  refine Real.abs_le_sqrt ?_
  nlinarith [abs_le.2 t.2, sq_abs (t : ℝ), abs_nonneg (t : ℝ)]

/-! ### Tautness -/

theorem isOpen_upper : IsOpen {x : ClosedBall 3 | 0 < x.val 2} :=
  isOpen_lt continuous_const
    ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val)

theorem isOpen_lower : IsOpen {x : ClosedBall 3 | x.val 2 < 0} :=
  isOpen_lt ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val) continuous_const

theorem cap_one_subset_upper : cap 1 ⊆ {x | 0 < x.val 2} := fun x hx => by
  have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have h := hx.2
  rw [one_mul] at h
  exact this.trans_le h

theorem cap_neg_subset_lower : cap (-1) ⊆ {x | x.val 2 < 0} := fun x hx => by
  have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have h := hx.2
  show x.val 2 < 0
  linarith

theorem notMem_cap_neg {x : ClosedBall 3} (h : x ∈ cap 1) : x ∉ cap (-1) := fun h' =>
  lt_asymm (show 0 < x.val 2 from cap_one_subset_upper h)
    (show x.val 2 < 0 from cap_neg_subset_lower h')

theorem isPreconnected_cap {σ : ℝ} (hσ : σ ^ 2 = 1) : IsPreconnected (cap σ) := by
  rw [isPreconnected_iff_preconnectedSpace]
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  exact (capDisc σ hσ).symm.surjective.denseRange.preconnectedSpace
    (capDisc σ hσ).symm.continuous

theorem exists_subset_cap_of_isPreconnected {T : Set (ClosedBall 3)} (hT : IsPreconnected T)
    (hne : T.Nonempty) (hsub : T ⊆ cap 1 ∪ cap (-1)) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ T ⊆ cap σ := by
  obtain ⟨x, hx⟩ := hne
  have hd : Disjoint {x : ClosedBall 3 | 0 < x.val 2} {x : ClosedBall 3 | x.val 2 < 0} :=
    disjoint_left.2 fun y (h1 : 0 < y.val 2) (h2 : y.val 2 < 0) => lt_asymm h1 h2
  have hcov : T ⊆ {x : ClosedBall 3 | 0 < x.val 2} ∪ {x | x.val 2 < 0} :=
    hsub.trans (union_subset_union cap_one_subset_upper cap_neg_subset_lower)
  rcases hsub hx with h | h
  · refine ⟨1, one_pow 2, fun y hy => (hsub hy).resolve_right fun h' => ?_⟩
    exact disjoint_left.1 hd (hT.subset_left_of_subset_union isOpen_upper isOpen_lower hd hcov
      ⟨x, hx, cap_one_subset_upper h⟩ hy) (cap_neg_subset_lower h')
  · refine ⟨-1, by norm_num, fun y hy => (hsub hy).resolve_left fun h' => ?_⟩
    exact disjoint_left.1 hd (cap_one_subset_upper h')
      (hT.subset_right_of_subset_union isOpen_upper isOpen_lower hd hcov
        ⟨x, hx, cap_neg_subset_lower h⟩ hy)

/-! ### The class of `R` -/

/-- The height of the twofold turn. -/
def turn (x : ClosedBall 3) : ℝ :=
  2 * Real.pi * (1 + max (-1) (min 1 (Real.sqrt 2 * x.val 2)))

theorem continuous_turn : Continuous turn := by
  have : Continuous fun x : ClosedBall 3 => x.val 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val
  unfold turn
  fun_prop

theorem turn_of_mem_cap_one {x : ClosedBall 3} (hx : x ∈ cap 1) :
    turn x = 2 * Real.pi * 2 := by
  have h : (Real.sqrt 2)⁻¹ ≤ x.val 2 := by simpa using hx.2
  have : 1 ≤ Real.sqrt 2 * x.val 2 := by
    rwa [mul_comm, ← div_le_iff₀ (by positivity), one_div]
  rw [turn, min_eq_left this]; norm_num

theorem turn_of_mem_cap_neg {x : ClosedBall 3} (hx : x ∈ cap (-1)) : turn x = 0 := by
  have h : (Real.sqrt 2)⁻¹ ≤ -x.val 2 := by simpa using hx.2
  have : 1 ≤ -x.val 2 * Real.sqrt 2 := by
    rwa [← div_le_iff₀ (by positivity), one_div]
  rw [turn, min_eq_right (by linarith), max_eq_left (by linarith)]; norm_num

/-- Two parallel discs, one over each half of the turn. -/
def twoDiscs : Set (ClosedBall 3) :=
  {x | Real.sqrt 2 * x.val 2 = 1 / 2 ∨ Real.sqrt 2 * x.val 2 = -(1 / 2)}

theorem abs_lt_one_of_exp_turn_ne {x : ClosedBall 3} (h : Circle.exp (turn x) ≠ 1) :
    |Real.sqrt 2 * x.val 2| < 1 ∧ x.val 2 ≠ 0 := by
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, fun h0 => h ?_⟩
  · by_contra hle
    rw [turn, min_eq_right (by linarith), max_eq_left (not_lt.1 hle)] at h
    simp at h
  · by_contra hle
    rw [turn, min_eq_left (not_lt.1 hle), show (2 : ℝ) * Real.pi * (1 + max (-1) 1) =
      2 * Real.pi + 2 * Real.pi by norm_num; ring, Circle.exp_add] at h
    simp at h
  · rw [turn, h0]; simp

theorem turn_of_abs_le {x : ClosedBall 3} (h : |Real.sqrt 2 * x.val 2| ≤ 1) :
    turn x = 2 * Real.pi * (1 + Real.sqrt 2 * x.val 2) := by
  rw [turn, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem preimage_exp_turn : (fun x => Circle.exp (turn x)) ⁻¹' {Circle.exp Real.pi} = twoDiscs := by
  ext x
  constructor
  · intro (hx : Circle.exp (turn x) = Circle.exp Real.pi)
    have hne : Circle.exp (turn x) ≠ 1 := by
      rw [hx, Ne, ← Circle.exp_zero, Circle.exp_eq_exp]
      rintro ⟨m, hm⟩
      have h2 : (1 : ℝ) = m * 2 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have h3 : (1 : ℤ) = m * 2 := by exact_mod_cast h2
      omega
    obtain ⟨hlt, -⟩ := abs_lt_one_of_exp_turn_ne hne
    rw [turn_of_abs_le hlt.le, Circle.exp_eq_exp] at hx
    obtain ⟨m, hm⟩ := hx
    have hw : Real.sqrt 2 * x.val 2 = m - 1 / 2 := by
      refine mul_left_cancel₀ (two_mul Real.pi ▸ by positivity : (2 * Real.pi) ≠ 0) ?_
      linarith
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    rw [hw] at h1 h2
    have : m = 0 ∨ m = 1 := by
      have a : (-1 : ℤ) < m := by
        have : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
        exact_mod_cast this
      have b : m < 2 := by
        have : (m : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    rcases this with rfl | rfl
    · exact Or.inr (by rw [hw]; norm_num)
    · exact Or.inl (by rw [hw]; norm_num)
  · rintro (h | h)
    · show Circle.exp (turn x) = _
      rw [turn_of_abs_le (by rw [h]; norm_num), h, show 2 * Real.pi * (1 + 1 / 2) =
        Real.pi + 2 * Real.pi by ring, Circle.exp_add_two_pi]
    · show Circle.exp (turn x) = _
      rw [turn_of_abs_le (by rw [h]; norm_num), h]
      congr 1; ring

/-- The radius of the slice at height `z`. -/
def sliceRadius (z : ℝ) : ℝ := Real.sqrt (1 - z ^ 2)

theorem sliceRadius_pos {z : ℝ} (h : |Real.sqrt 2 * z| ≤ 1) : 0 < sliceRadius z := by
  refine Real.sqrt_pos.2 ?_
  have := (sq_le_one_iff_abs_le_one _).2 h
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at this
  nlinarith

/-- The point at height `z'` over the relative position of the point `v`. -/
def moveSlice (v : EuclideanSpace ℝ (Fin 3)) (z' : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[sliceRadius z' / sliceRadius (v 2) * v 0, sliceRadius z' / sliceRadius (v 2) * v 1, z']

theorem norm_moveSlice_le {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1)
    (h : |Real.sqrt 2 * v 2| ≤ 1) {z' : ℝ} (h' : |Real.sqrt 2 * z'| ≤ 1) :
    ‖moveSlice v z'‖ ≤ 1 := by
  have a := sliceRadius_pos h
  have b := sliceRadius_pos h'
  have a2 : sliceRadius (v 2) ^ 2 = 1 - v 2 ^ 2 := Real.sq_sqrt (Real.sqrt_pos.1 a).le
  have b2 : sliceRadius z' ^ 2 = 1 - z' ^ 2 := Real.sq_sqrt (Real.sqrt_pos.1 b).le
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one] at hv ⊢
  simp [sq_abs] at hv
  simp [moveSlice, sq_abs, mul_pow, div_pow, a2, b2]
  have hd : 0 < 1 - v 2 ^ 2 := Real.sqrt_pos.1 a
  have hq : (1 - z' ^ 2) / (1 - v 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) ≤ 1 - z' ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_pos.1 b).le
  linarith

theorem moveSlice_moveSlice {v : EuclideanSpace ℝ (Fin 3)} (h : |Real.sqrt 2 * v 2| ≤ 1) {z' : ℝ}
    (h' : |Real.sqrt 2 * z'| ≤ 1) : moveSlice (moveSlice v z') (v 2) = v := by
  have a := sliceRadius_pos h
  have b := sliceRadius_pos h'
  ext i
  fin_cases i <;> simp [moveSlice] <;> field_simp

/-- The height of the disc under or over a point off the equator. -/
def discHeight (x : ClosedBall 3) : ℝ := x.val 2 / |x.val 2| / (2 * Real.sqrt 2)

theorem discHeight_mem {x : ClosedBall 3} (h : x.val 2 ≠ 0) :
    (0 < x.val 2 ∧ Real.sqrt 2 * discHeight x = 1 / 2) ∨
      (x.val 2 < 0 ∧ Real.sqrt 2 * discHeight x = -(1 / 2)) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rcases h.lt_or_gt with h' | h'
  · refine Or.inr ⟨h', ?_⟩
    rw [discHeight, abs_of_neg h', div_neg, div_self h]; field_simp
  · refine Or.inl ⟨h', ?_⟩
    rw [discHeight, abs_of_pos h', div_self h]; field_simp

theorem abs_discHeight_le {x : ClosedBall 3} (h : x.val 2 ≠ 0) :
    |Real.sqrt 2 * discHeight x| ≤ 1 := by
  rcases discHeight_mem h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> norm_num

theorem abs_le_of_mem_twoDiscs {y : ClosedBall 3} (h : y ∈ twoDiscs) :
    |Real.sqrt 2 * y.val 2| ≤ 1 := by
  rcases h with e | e <;> rw [e] <;> norm_num

/-- The fraction of a turn of a point of the circle other than `1`. -/
def fraction (w : Circle) : ℝ :=
  (Real.pi + Complex.arg (w * Circle.exp Real.pi : Circle)) / (2 * Real.pi)

theorem fraction_exp {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    fraction (Circle.exp (2 * Real.pi * s)) = s := by
  have hpi := Real.pi_pos
  rw [fraction, ← Circle.exp_add, show 2 * Real.pi * s + Real.pi =
    (2 * Real.pi * s - Real.pi) + 2 * Real.pi by ring, Circle.exp_add_two_pi,
    Circle.arg_exp (by nlinarith) (by nlinarith)]
  field_simp; ring

theorem exp_fraction (w : Circle) : Circle.exp (2 * Real.pi * fraction w) = w := by
  have hpi := Real.pi_pos
  rw [fraction, mul_div_cancel₀ _ (by positivity), Circle.exp_add, Circle.exp_arg, mul_left_comm,
    ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, mul_one]

theorem fraction_mem {w : Circle} (hw : w ≠ 1) : fraction w ∈ Ioo (0 : ℝ) 1 := by
  have hpi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg ((w * Circle.exp Real.pi : Circle) : ℂ)
  have h2 := Complex.arg_le_pi ((w * Circle.exp Real.pi : Circle) : ℂ)
  have h3 : fraction w ≠ 1 := fun e => hw (by
    rw [← exp_fraction w, e, mul_one, Circle.exp_two_pi])
  have h4 : fraction w ≤ 1 := by
    rw [fraction, div_le_one (by positivity)]; linarith
  exact ⟨div_pos (by linarith) (by positivity), lt_of_le_of_ne h4 h3⟩

theorem continuousOn_fraction : ContinuousOn fraction {w | w ≠ 1} := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ((continuousAt_const.add ?_).div_const _)
  refine (Complex.continuousAt_arg ?_).comp
    (f := fun w : Circle => ((w * Circle.exp Real.pi : Circle) : ℂ))
    (continuous_subtype_val.comp (continuous_id.mul continuous_const)).continuousAt
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun e => (fraction_mem hw).2.ne ?_, Circle.coe_ne_zero _⟩
  rw [fraction, e]; field_simp; ring

/-- The height in the slab of the disc `y` at the point `w` of the circle. -/
def slabHeight (w : Circle) (y : ClosedBall 3) : ℝ :=
  (fraction w - (1 / 2 - Real.sqrt 2 * y.val 2)) / Real.sqrt 2

theorem slabHeight_cases {w : Circle} (hw : w ≠ 1) {y : ClosedBall 3} (hy : y ∈ twoDiscs) :
    (Real.sqrt 2 * y.val 2 = 1 / 2 ∧ Real.sqrt 2 * slabHeight w y = fraction w ∧
        0 < slabHeight w y) ∨
      (Real.sqrt 2 * y.val 2 = -(1 / 2) ∧ Real.sqrt 2 * slabHeight w y = fraction w - 1 ∧
        slabHeight w y < 0) := by
  obtain ⟨h0, h1⟩ := fraction_mem hw
  have hs : 0 < Real.sqrt 2 := by positivity
  rcases hy with e | e
  · refine Or.inl ⟨e, ?_, ?_⟩
    · rw [slabHeight, e]; field_simp; ring
    · exact div_pos (by linarith) hs
  · refine Or.inr ⟨e, ?_, ?_⟩
    · rw [slabHeight, e]; field_simp; ring
    · exact div_neg_of_neg_of_pos (by linarith) hs

theorem abs_slabHeight_lt {w : Circle} (hw : w ≠ 1) {y : ClosedBall 3} (hy : y ∈ twoDiscs) :
    |Real.sqrt 2 * slabHeight w y| < 1 := by
  obtain ⟨h0, h1⟩ := fraction_mem hw
  rcases slabHeight_cases hw hy with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e, abs_lt] <;>
    constructor <;> linarith

/-- The turn as a map to the circle. -/
def turnMap : C(ClosedBall 3, Circle) :=
  ⟨fun x => Circle.exp (turn x), Circle.exp.continuous.comp continuous_turn⟩

/-- Off the fibre of `1` the turn is a product. -/
def slabHomeomorph : ↥(turnMap ⁻¹' {w | w ≠ 1}) ≃ₜ ↥{w : Circle | w ≠ 1} × ↥twoDiscs where
  toFun x := (⟨turnMap x.1, x.2⟩, ⟨ClosedBall.mk (moveSlice x.1.val (discHeight x.1))
    (norm_moveSlice_le x.1.norm_val_le (abs_lt_one_of_exp_turn_ne x.2).1.le
      (abs_discHeight_le (abs_lt_one_of_exp_turn_ne x.2).2)), by
    rcases discHeight_mem (abs_lt_one_of_exp_turn_ne x.2).2 with ⟨-, e⟩ | ⟨-, e⟩
    exacts [Or.inl (by simpa [moveSlice] using e), Or.inr (by simpa [moveSlice] using e)]⟩)
  invFun q := ⟨ClosedBall.mk (moveSlice q.2.1.val (slabHeight q.1.1 q.2.1))
      (norm_moveSlice_le q.2.1.norm_val_le (abs_le_of_mem_twoDiscs q.2.2)
        (abs_slabHeight_lt q.1.2 q.2.2).le), by
    have hlt := abs_slabHeight_lt q.1.2 q.2.2
    show Circle.exp _ ≠ 1
    rw [turn_of_abs_le (by simpa [moveSlice] using hlt.le)]
    simp only [ClosedBall.val_mk, moveSlice]
    simp
    rcases slabHeight_cases q.1.2 q.2.2 with ⟨-, e, -⟩ | ⟨-, e, -⟩
    · rw [e, mul_add, mul_one, add_comm, Circle.exp_add_two_pi, exp_fraction]; exact q.1.2
    · rw [e, show 2 * Real.pi * (1 + (fraction q.1.1 - 1)) = 2 * Real.pi * fraction q.1.1 by ring,
        exp_fraction]
      exact q.1.2⟩
  left_inv x := by
    obtain ⟨hlt, hne⟩ := abs_lt_one_of_exp_turn_ne x.2
    refine Subtype.ext (ClosedBall.ext ?_)
    show moveSlice (moveSlice x.1.val (discHeight x.1)) (slabHeight (Circle.exp (turn x.1)) _) = _
    have hh : slabHeight (Circle.exp (turn x.1)) (ClosedBall.mk (moveSlice x.1.val (discHeight x.1))
        (norm_moveSlice_le x.1.norm_val_le hlt.le (abs_discHeight_le hne))) = x.1.val 2 := by
      have hs : Real.sqrt 2 ≠ 0 := by positivity
      obtain ⟨h1, h2⟩ := abs_lt.1 hlt
      rcases discHeight_mem hne with ⟨hp, e⟩ | ⟨hp, e⟩
      · have hz : 0 < Real.sqrt 2 * x.1.val 2 := mul_pos (by positivity) hp
        rw [slabHeight, turn_of_abs_le hlt.le, mul_add, mul_one, add_comm, Circle.exp_add_two_pi,
          fraction_exp hz h2]
        simp [moveSlice, e]
      · have hz : Real.sqrt 2 * x.1.val 2 < 0 := mul_neg_of_pos_of_neg (by positivity) hp
        rw [slabHeight, turn_of_abs_le hlt.le, fraction_exp (by linarith) (by linarith)]
        simp [moveSlice, e]
        field_simp; ring
    rw [hh]
    exact moveSlice_moveSlice hlt.le (abs_discHeight_le hne)
  right_inv q := by
    have hlt := abs_slabHeight_lt q.1.2 q.2.2
    have hd : discHeight (ClosedBall.mk (moveSlice q.2.1.val (slabHeight q.1.1 q.2.1))
        (norm_moveSlice_le q.2.1.norm_val_le (abs_le_of_mem_twoDiscs q.2.2) hlt.le)) =
          q.2.1.val 2 := by
      have hs : Real.sqrt 2 ≠ 0 := by positivity
      have hz : slabHeight q.1.1 q.2.1 ≠ 0 := by
        rcases slabHeight_cases q.1.2 q.2.2 with ⟨-, -, h⟩ | ⟨-, -, h⟩
        exacts [h.ne', h.ne]
      refine mul_left_cancel₀ hs ?_
      rcases slabHeight_cases q.1.2 q.2.2 with ⟨e, -, h⟩ | ⟨e, -, h⟩
      · rcases discHeight_mem (x := ClosedBall.mk _ (norm_moveSlice_le q.2.1.norm_val_le
          (abs_le_of_mem_twoDiscs q.2.2) hlt.le)) (by simpa [moveSlice] using hz) with
          ⟨-, d⟩ | ⟨d, -⟩
        · rw [d, e]
        · simp [moveSlice] at d; linarith
      · rcases discHeight_mem (x := ClosedBall.mk _ (norm_moveSlice_le q.2.1.norm_val_le
          (abs_le_of_mem_twoDiscs q.2.2) hlt.le)) (by simpa [moveSlice] using hz) with
          ⟨d, -⟩ | ⟨-, d⟩
        · simp [moveSlice] at d; linarith
        · rw [d, e]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (ClosedBall.ext ?_))
    · show Circle.exp (turn _) = _
      rw [turn_of_abs_le (by simpa [moveSlice] using hlt.le)]
      simp [moveSlice]
      rcases slabHeight_cases q.1.2 q.2.2 with ⟨-, e, -⟩ | ⟨-, e, -⟩
      · rw [e, mul_add, mul_one, add_comm, Circle.exp_add_two_pi, exp_fraction]
      · rw [e, show 2 * Real.pi * (1 + (fraction q.1.1 - 1)) = 2 * Real.pi * fraction q.1.1 by ring,
          exp_fraction]
    · show moveSlice _ (discHeight _) = _
      rw [hd]
      exact moveSlice_moveSlice (abs_le_of_mem_twoDiscs q.2.2) hlt.le
  continuous_toFun := by
    have hc : ∀ i, Continuous fun x : ↥(turnMap ⁻¹' {w | w ≠ 1}) => x.1.val i := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        ClosedBall.continuous_val).comp continuous_subtype_val
    refine ((turnMap.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      ((Continuous.subtype_mk ?_ _).subtype_mk _)
    have hh : Continuous fun x : ↥(turnMap ⁻¹' {w | w ≠ 1}) => discHeight x.1 :=
      ((hc 2).div₀ (hc 2).abs fun x => abs_ne_zero.2 (abs_lt_one_of_exp_turn_ne x.2).2).div_const _
    have hq : Continuous fun x : ↥(turnMap ⁻¹' {w | w ≠ 1}) =>
        sliceRadius (discHeight x.1) / sliceRadius (x.1.val 2) :=
      ((continuous_const.sub (hh.pow 2)).sqrt).div₀ ((continuous_const.sub ((hc 2).pow 2)).sqrt)
        fun x => (sliceRadius_pos (abs_lt_one_of_exp_turn_ne x.2).1.le).ne'
    unfold moveSlice
    fun_prop
  continuous_invFun := by
    have hc : ∀ i, Continuous fun q : ↥{w : Circle | w ≠ 1} × ↥twoDiscs => q.2.1.val i := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        ClosedBall.continuous_val).comp (continuous_subtype_val.comp continuous_snd)
    have hf : Continuous fun q : ↥{w : Circle | w ≠ 1} × ↥twoDiscs => fraction q.1.1 :=
      (continuousOn_fraction.domRestrict).comp continuous_fst
    refine (Continuous.subtype_mk ?_ _).subtype_mk _
    have hh : Continuous fun q : ↥{w : Circle | w ≠ 1} × ↥twoDiscs => slabHeight q.1.1 q.2.1 :=
      (hf.sub (continuous_const.sub ((hc 2).const_smul (Real.sqrt 2)))).div_const _
    have hq : Continuous fun q : ↥{w : Circle | w ≠ 1} × ↥twoDiscs =>
        sliceRadius (slabHeight q.1.1 q.2.1) / sliceRadius (q.2.1.val 2) :=
      ((continuous_const.sub (hh.pow 2)).sqrt).div₀ ((continuous_const.sub ((hc 2).pow 2)).sqrt)
        fun q => (sliceRadius_pos (abs_le_of_mem_twoDiscs q.2.2)).ne'
    unfold moveSlice
    fun_prop

end

end Sutured.Test
