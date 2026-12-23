/-
The band with two holes as the standard sphere with two holes.
-/
import Canon.Lemmas.Bordism.StereographicMotion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.PairSphere
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The band as the standard sphere with two holes

In the coordinate `v = 1 / (z / 2 - 1)` the standard hole about `2` is the outside of the radius
`4` and the one about `0` is the disc of radius `4 / 15` about `-16 / 15`, on which `v ↦ -1 - 1 / v`
gives the parametrisation of the band.  That map differs from the identity by a contraction, so it
extends to a homeomorphism of the plane which fixes the outside of the radius `4`.

## Main definitions

* `BordismPresentation.ModularFunctor.pairStandard`: the band as a standard sphere.
-/

open scoped Manifold Topology unitInterval NNReal
open BordismB BordismB.ParametrizedSurface BordismB.StereoSphere Metric Set Function
open BordismPresentation.GenusZero (isOrientationPreservingAt_affine)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The centre of the disc of the hole `0`. -/
def pairCentre : ℂ := (-16 / 15 : ℝ)

/-- The retraction onto the disc of the hole `0` along the rays from its centre. -/
def pairClamp (v : ℂ) : ℂ :=
  pairCentre + ((4 / 15) / max (4 / 15) ‖v - pairCentre‖ : ℝ) • (v - pairCentre)

/-- `1` on the disc of the hole `0`, `0` at the distance `8 / 3` from it. -/
def pairBump (v : ℂ) : ℝ :=
  max 0 (1 - 3 / 8 * max 0 (‖v - pairCentre‖ - 4 / 15))

/-- The change of `v ↦ -1 - 1 / v` against the identity. -/
def pairShift (v : ℂ) : ℂ :=
  -1 - v⁻¹ - v

/-- The change of the standard parametrisation. -/
def pairEdit (v : ℂ) : ℂ :=
  pairBump v • pairShift (pairClamp v)

theorem pairClamp_mem (v : ℂ) : ‖pairClamp v - pairCentre‖ ≤ 4 / 15 := by
  rw [pairClamp, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

theorem pairClamp_of_le {v : ℂ} (h : ‖v - pairCentre‖ ≤ 4 / 15) : pairClamp v = v := by
  simp [pairClamp, max_eq_left h]

/-- **The retraction onto a disc does not stretch.** -/
theorem norm_pairClamp_sub_le (x y : ℂ) : ‖pairClamp x - pairClamp y‖ ≤ ‖x - y‖ := by
  set r : ℝ := 4 / 15 with hr
  set a := x - pairCentre with ha
  set b := y - pairCentre with hb
  have hr0 : (0 : ℝ) < r := by norm_num [hr]
  have e : pairClamp x - pairClamp y = (r / max r ‖a‖) • a - (r / max r ‖b‖) • b := by
    simp [pairClamp, hr, ha, hb]
  rw [e, show x - y = a - b by simp [ha, hb], ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  set α := r / max r ‖a‖
  set β := r / max r ‖b‖
  have hα : α * ‖a‖ = min r ‖a‖ := by
    rcases le_total r ‖a‖ with h | h
    · rw [show α = r / ‖a‖ by simp [α, max_eq_right h], min_eq_left h,
        div_mul_cancel₀ _ (hr0.trans_le h).ne']
    · rw [show α = 1 by simp [α, max_eq_left h, hr0.ne'], min_eq_right h, one_mul]
  have hβ : β * ‖b‖ = min r ‖b‖ := by
    rcases le_total r ‖b‖ with h | h
    · rw [show β = r / ‖b‖ by simp [β, max_eq_right h], min_eq_left h,
        div_mul_cancel₀ _ (hr0.trans_le h).ne']
    · rw [show β = 1 by simp [β, max_eq_left h, hr0.ne'], min_eq_right h, one_mul]
  have h1 : (min r ‖a‖ - min r ‖b‖) ^ 2 ≤ (‖a‖ - ‖b‖) ^ 2 :=
    sq_le_sq.2 (abs_min_sub_min_le_max r ‖a‖ r ‖b‖ |>.trans (by simp))
  have h2 : α * β ≤ 1 := mul_le_one₀ ((div_le_one (by positivity)).2 (le_max_left _ _))
    (by positivity) ((div_le_one (by positivity)).2 (le_max_left _ _))
  have h3 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (real_inner_le_norm a b))
  rw [← hα, ← hβ] at h1
  nlinarith

theorem pairBump_le_one (v : ℂ) : pairBump v ≤ 1 :=
  max_le zero_le_one (by linarith [le_max_left (0 : ℝ) (‖v - pairCentre‖ - 4 / 15)])

theorem pairBump_nonneg (v : ℂ) : 0 ≤ pairBump v :=
  le_max_left _ _

theorem abs_pairBump_sub_le (x y : ℂ) : |pairBump x - pairBump y| ≤ 3 / 8 * ‖x - y‖ := by
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
  simp only [sub_self, abs_zero, sub_sub_sub_cancel_left, ← mul_sub, abs_mul]
  refine max_le (by positivity) (mul_le_mul (by norm_num) ?_ (abs_nonneg _) (by norm_num))
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp) ?_)
  rw [sub_sub_sub_cancel_right, abs_sub_comm]
  simpa using abs_norm_sub_norm_le (x - pairCentre) (y - pairCentre)

/-- The disc of the hole `0` is that of the inverses of the disc of radius `1 / 4` about `-1`. -/
theorem mem_pairDisc_iff (v : ℂ) :
    ‖v - pairCentre‖ ≤ 4 / 15 ↔ 4 * ‖1 + v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← sq_le_sq₀ (by positivity) (norm_nonneg v),
    mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, pairCentre, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> intro h <;> nlinarith

theorem ne_zero_of_mem_pairDisc {v : ℂ} (h : ‖v - pairCentre‖ ≤ 4 / 15) : v ≠ 0 := fun h0 => by
  have := (mem_pairDisc_iff v).1 h
  norm_num [h0] at this

/-- On the disc the change is a contraction. -/
theorem norm_pairShift_sub_le {u v : ℂ} (hu : ‖u - pairCentre‖ ≤ 4 / 15)
    (hv : ‖v - pairCentre‖ ≤ 4 / 15) : ‖pairShift u - pairShift v‖ ≤ 9 / 16 * ‖u - v‖ := by
  have hu0 := ne_zero_of_mem_pairDisc hu
  have hv0 := ne_zero_of_mem_pairDisc hv
  have e : pairShift u - pairShift v = (u⁻¹ * v⁻¹ - 1) * (u - v) := by
    unfold pairShift
    field_simp
    ring
  have hne : ∀ w : ℂ, ‖w - pairCentre‖ ≤ 4 / 15 → ‖w⁻¹ + 1‖ ≤ 1 / 4 := fun w hw => by
    have hw0 := ne_zero_of_mem_pairDisc hw
    rw [show w⁻¹ + 1 = (1 + w) / w by field_simp, norm_div, div_le_iff₀ (norm_pos_iff.2 hw0)]
    linarith [(mem_pairDisc_iff w).1 hw]
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [show u⁻¹ * v⁻¹ - 1 = (u⁻¹ + 1) * (v⁻¹ + 1) - (u⁻¹ + 1) - (v⁻¹ + 1) by ring]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le (hne u hu) (hne v hv))
    (hne u hu)) (hne v hv)).trans ?_
  norm_num

theorem norm_pairShift_le {u : ℂ} (hu : ‖u - pairCentre‖ ≤ 4 / 15) :
    ‖pairShift u‖ ≤ 277 / 240 := by
  have hc : ‖pairShift pairCentre‖ = 241 / 240 := by
    rw [show pairShift pairCentre = ((241 / 240 : ℝ) : ℂ) by
      unfold pairShift pairCentre; push_cast; norm_num, Complex.norm_real]
    norm_num
  have h := norm_pairShift_sub_le hu (v := pairCentre) (by norm_num)
  linarith [norm_le_norm_add_norm_sub' (pairShift u) (pairShift pairCentre)]

/-- **The change is a contraction of the plane.** -/
theorem norm_pairEdit_sub_le (x y : ℂ) :
    ‖pairEdit x - pairEdit y‖ ≤ 1911 / 1920 * ‖x - y‖ := by
  have e : pairEdit x - pairEdit y = (pairBump x - pairBump y) • pairShift (pairClamp x) +
      pairBump y • (pairShift (pairClamp x) - pairShift (pairClamp y)) := by
    simp only [pairEdit, Complex.real_smul]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (pairBump_nonneg y)]
  have h1 := mul_le_mul (abs_pairBump_sub_le x y) (norm_pairShift_le (pairClamp_mem x))
    (norm_nonneg _) (by positivity)
  have h2 := (norm_pairShift_sub_le (pairClamp_mem x) (pairClamp_mem y)).trans
    (mul_le_mul_of_nonneg_left (norm_pairClamp_sub_le x y) (by norm_num))
  have h3 := mul_le_mul (pairBump_le_one y) h2 (norm_nonneg _) zero_le_one
  linarith

theorem pairEdit_of_ge {v : ℂ} (h : 4 ≤ ‖v‖) : pairEdit v = 0 := by
  have hc : ‖pairCentre‖ = 16 / 15 := by
    rw [pairCentre, Complex.norm_real]; norm_num
  have h' := norm_sub_norm_le v pairCentre
  have h'' := le_max_right (0 : ℝ) (‖v - pairCentre‖ - 4 / 15)
  rw [pairEdit, show pairBump v = 0 from max_eq_left (by linarith), zero_smul]

theorem pairEdit_of_mem {v : ℂ} (h : ‖v - pairCentre‖ ≤ 4 / 15) :
    v + pairEdit v = -1 - v⁻¹ := by
  rw [pairEdit, pairClamp_of_le h, pairBump, max_eq_left (sub_nonpos.2 h)]
  simp [pairShift]

theorem continuous_pairEdit : Continuous pairEdit :=
  (LipschitzWith.of_dist_le_mul (K := ⟨1911 / 1920, by norm_num⟩) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_pairEdit_sub_le x y).continuous

theorem antilipschitz_pairStretch (t : I) :
    AntilipschitzWith (1920 / 9 : ℝ≥0) fun v => v + (t : ℝ) • pairEdit v := by
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : ‖(t : ℝ) • pairEdit x - (t : ℝ) • pairEdit y‖ ≤ 1911 / 1920 * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (norm_pairEdit_sub_le x y)
  have h2 : ‖x - y‖ ≤ ‖x + (t : ℝ) • pairEdit x - (y + (t : ℝ) • pairEdit y)‖ +
      ‖(t : ℝ) • pairEdit x - (t : ℝ) • pairEdit y‖ := by
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_sub_le _ _)
    abel
  push_cast
  linarith

theorem bijective_pairStretch (t : I) : Bijective fun v => v + (t : ℝ) • pairEdit v := by
  refine ⟨(antilipschitz_pairStretch t).injective, fun y => ?_⟩
  have hK : ContractingWith ⟨1911 / 1920, by norm_num⟩ fun v => y - (t : ℝ) • pairEdit v := by
    refine ⟨show (1911 / 1920 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul,
      Real.norm_of_nonneg t.2.1, norm_sub_rev x z]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (norm_pairEdit_sub_le z x)
  exact ⟨_, (eq_sub_iff_add_eq).1 (hK.fixedPoint_isFixedPt).symm⟩

/-- The part `t` of the change, as a homeomorphism of the plane. -/
def pairStretch (t : I) : ℂ ≃ₜ ℂ where
  toEquiv := Equiv.ofBijective _ (bijective_pairStretch t)
  continuous_toFun := continuous_id.add (continuous_pairEdit.const_smul (t : ℝ))
  continuous_invFun := ((antilipschitz_pairStretch t).to_rightInverse
    (Equiv.ofBijective _ (bijective_pairStretch t)).apply_symm_apply).continuous

theorem pairStretch_apply (t : I) (v : ℂ) : pairStretch t v = v + (t : ℝ) • pairEdit v :=
  rfl

/-- The change of the standard parametrisation, on the sphere. -/
def pairStretchMap : S2 ≃ₜ S2 :=
  sphereMap (pairStretch 1)

theorem pairStretchMap_model (v : ℂ) : pairStretchMap (StereoSphere.model (v : OnePoint ℂ)) =
    StereoSphere.model ((v + pairEdit v : ℂ) : OnePoint ℂ) := by
  refine (sphereMap_model (pairStretch 1) v).trans ?_
  rw [pairStretch_apply, Icc.coe_one, one_smul]

theorem pairStretchMap_infty :
    pairStretchMap (StereoSphere.model OnePoint.infty) = StereoSphere.model OnePoint.infty :=
  sphereMap_infty (pairStretch 1)

theorem preserves_pairStretchMap :
    (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation pairStretchMap :=
  preserves_sphereMap (F := pairStretch) (R := 4)
    (continuous_snd.add ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_pairEdit.comp continuous_snd)))
    (fun z => by simp [pairStretch_apply])
    (fun t z hz => by simp [pairStretch_apply, pairEdit_of_ge hz]) 1

/-- **The band is the standard sphere with two holes.** -/
def pairStandard : StandardSphere pairSphere 2 where
  order := Equiv.refl _
  model := ((affineHomeomorph (1 / 2 : ℂ) (-1) (by norm_num)).onePointCongr.trans
    StereoSphere.model).trans (invert.trans (pairStretchMap.trans invert))
  preserves z := by
    have hH : (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
        (ClosedOrientedManifold.sphere 2).orientation
        (invert.trans (pairStretchMap.trans invert)) :=
      preserves_invert.trans_of_isInteriorPoint (preserves_pairStretchMap.trans_of_isInteriorPoint
        preserves_invert fun _ _ => BoundarylessManifold.isInteriorPoint)
        fun _ _ => BoundarylessManifold.isInteriorPoint
    exact ((preservesOrientationAt_model (1 / 2 * z + -1)).comp_right
      (g := fun w : ℂ => 1 / 2 * w + -1)
      (isOrientationPreservingAt_affine (by norm_num) _ z)).comp_homeomorph
      (StereoSphere.model.continuous.comp
        (OnePoint.continuous_coe.comp (by fun_prop))).continuousAt hH
  disc_eq := Fin.forall_fin_two.2 ⟨fun w hw => by
      rw [mem_closedBall_zero_iff] at hw
      show pairFlip (pairPoint w) = invert (pairStretchMap (invert (StereoSphere.model
        ((1 / 2 * (2 * ((0 : Fin 2) : ℕ) + w / 2) + -1 : ℂ) : OnePoint ℂ))))
      set a : ℂ := w / 4 - 1 with ha
      have ha0 : a ≠ 0 := fun h => by
        have hw4 : w = 4 := by linear_combination 4 * (ha.symm.trans h)
        norm_num [hw4] at hw
      have hv : ‖a⁻¹ - pairCentre‖ ≤ 4 / 15 := by
        have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
        rw [mem_pairDisc_iff, show 1 + a⁻¹ = (w / 4) / a by field_simp; rw [ha]; ring, norm_div,
          norm_div, norm_inv, Complex.norm_ofNat]
        field_simp
        linarith
      rw [show (1 / 2 * (2 * (((0 : Fin 2) : ℕ) : ℂ) + w / 2) + -1) = a by simp [ha]; ring,
        invert_model ha0, pairStretchMap_model, pairEdit_of_mem hv, inv_inv,
        show -1 - a = -w / 4 by rw [ha]; ring]
      by_cases h0 : w = 0
      · rw [h0, pairFlip_pairPoint_zero, neg_zero, zero_div, invert_model_zero]
      · rw [invert_model (by simpa using h0), pairFlip_pairPoint h0, pairPoint]
        congr 2
        field_simp
        norm_num,
    fun w hw => by
      rw [mem_closedBall_zero_iff] at hw
      show pairPoint w = invert (pairStretchMap (invert (StereoSphere.model
        ((1 / 2 * (2 * ((1 : Fin 2) : ℕ) + w / 2) + -1 : ℂ) : OnePoint ℂ))))
      rw [show (1 / 2 * (2 * (((1 : Fin 2) : ℕ) : ℂ) + w / 2) + -1) = w / 4 by simp; ring]
      by_cases h0 : w = 0
      · rw [h0, zero_div, invert_model_zero, pairStretchMap_infty,
          invert_model_infty, pairPoint, zero_div]
      · have h4 : 4 ≤ ‖(w / 4)⁻¹‖ := by
          rw [inv_div, norm_div, Complex.norm_ofNat, le_div_iff₀ (norm_pos_iff.2 h0)]
          linarith
        rw [invert_model (div_ne_zero h0 (by norm_num)), pairStretchMap_model,
          pairEdit_of_ge h4, add_zero,
          invert_model (inv_ne_zero (div_ne_zero h0 (by norm_num))), inv_inv, pairPoint]⟩

end BordismPresentation.ModularFunctor

end
