/-
Tests for the twists of the plane about a point.
-/
import Canon.Published2.PlaneTwist.Basic
import Canon.Braid.Homological.HalfTwist
import Canon.Surface.DehnTwist
import Canon.Lemmas.BordismPresentation.GenusZero.RoundBand
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Surface.AnnulusTwist
import Canon.Lemmas.Surface.MappingClassExamples

/-!
# Tests for `Published2.PlaneTwist.twist`

* The twist is the map that fixes the centre, keeps the distance to it and turns the direction
  from it by the given angle (`norm_twist_sub`, `oangle_twist`, `eq_twist`).  So it fixes a point
  exactly when the angle there is a whole number of turns, or the point is the centre
  (`twist_apply_eq_self_iff`).
* In the complex plane, in polar coordinates about the centre, it is `(θ, r) ↦ (θ + φ r, r)`
  (`twist_polar`).  For the angle `2π (r - 1)` on the annulus `1 ≤ r ≤ 2` this is the twist map
  `(θ, t) ↦ (θ + 2π t, t)` of Farb and Margalit (`twist_annulus`).  A quarter turn of the unit
  circle sends `1` to `I` (`twist_quarter_turn`).
* Twists with the same centre compose by adding their angle functions (`twist_add`), and a twist
  is joined to the identity by a continuous family of twists (`continuous_twist_smul`).
* The official notions: a smooth twist whose angle falls from one turn to zero is a right-handed
  Dehn twist about a circle (`isDehnTwist_twist`), and the half twist of the disc with punctures
  is a twist (`coe_halfTwist`).
-/

namespace Published2.PlaneTwist.Tests

open scoped Manifold ContDiff
open Set Module

section Plane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2)]
  (o : Orientation ℝ V (Fin 2)) (c : V) (φ ψ : C(ℝ, ℝ))

/-- The twist keeps the distance to the centre, so it maps every circle about the centre to
itself. -/
theorem norm_twist_sub (x : V) : ‖twist o c φ x - c‖ = ‖x - c‖ := by
  change ‖c + o.rotation (φ ‖x - c‖ : ℝ) (x - c) - c‖ = _
  rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map]

/-- The twist fixes its centre. -/
theorem twist_center : twist o c φ c = c :=
  sub_eq_zero.1 (norm_eq_zero.1 (by rw [norm_twist_sub, sub_self, norm_zero]))

/-- The twist turns the direction from the centre to a point by the value of the angle function
at the distance, in the positive sense. -/
theorem oangle_twist {x : V} (hx : x ≠ c) :
    o.oangle (x - c) (twist o c φ x - c) = (φ ‖x - c‖ : ℝ) := by
  change o.oangle (x - c) (c + o.rotation (φ ‖x - c‖ : ℝ) (x - c) - c) = _
  rw [add_sub_cancel_left, o.oangle_rotation_self_right (sub_ne_zero.2 hx)]

/-- These properties determine the twist: a map which fixes the centre, keeps the distance to it
and turns the direction from it by the given angle is the twist. -/
theorem eq_twist {f : V → V} (hc : f c = c) (hr : ∀ x, ‖f x - c‖ = ‖x - c‖)
    (ha : ∀ x, x ≠ c → o.oangle (x - c) (f x - c) = (φ ‖x - c‖ : ℝ)) : f = twist o c φ := by
  funext x
  rcases eq_or_ne x c with rfl | hx
  · rw [hc, twist_center]
  · have h := (o.rotation_oangle_eq_iff_norm_eq (x - c) (f x - c)).2 (hr x).symm
    rw [ha x hx] at h
    change _ = c + o.rotation (φ ‖x - c‖ : ℝ) (x - c)
    rw [h, add_sub_cancel]

/-- A point is fixed exactly when it is the centre or its circle is turned by a whole number of
turns.  So a twist by half a turn near the centre moves every point there. -/
theorem twist_apply_eq_self_iff (x : V) :
    twist o c φ x = x ↔ x = c ∨ ∃ k : ℤ, φ ‖x - c‖ = k * (2 * Real.pi) := by
  have h : twist o c φ x = x ↔ o.rotation (φ ‖x - c‖ : ℝ) (x - c) = x - c := by
    change c + _ = x ↔ _
    rw [← eq_sub_iff_add_eq']
  rw [h, o.rotation_eq_self_iff, sub_eq_zero, Real.Angle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, eq_comm]

/-- Twists with the same centre compose by adding their angle functions. -/
theorem twist_add (x : V) : twist o c (φ + ψ) x = twist o c φ (twist o c ψ x) := by
  change _ = c + o.rotation (φ ‖twist o c ψ x - c‖ : ℝ) (c + o.rotation (ψ ‖x - c‖ : ℝ) (x - c) - c)
  rw [norm_twist_sub, add_sub_cancel_left, o.rotation_rotation]
  rfl

/-- The twist with the angle function `0` is the identity. -/
theorem twist_zero : twist o c 0 = Homeomorph.refl V :=
  Homeomorph.ext fun x => (twist_apply_eq_self_iff o c 0 x).2 (Or.inr ⟨0, by simp⟩)

/-- The twists with the angle functions `t • φ` form a continuous family, which joins the
identity to the twist with the angle function `φ`. -/
theorem continuous_twist_smul :
    Continuous (fun p : ℝ × V => twist o c (p.1 • φ) p.2) ∧
      (∀ x, twist o c ((0 : ℝ) • φ) x = x) ∧ twist o c ((1 : ℝ) • φ) = twist o c φ := by
  refine ⟨?_, fun x => ?_, by rw [one_smul]⟩
  · change Continuous fun p : ℝ × V =>
      c + o.rotation (p.1 * φ ‖p.2 - c‖ : ℝ) (p.2 - c)
    simp only [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
    fun_prop
  · rw [zero_smul, twist_zero]
    rfl

/-- For the opposite orientation the twist turns the other way. -/
theorem twist_neg_orientation (x : V) : twist (-o) c φ x = twist o c (-φ) x := by
  change c + (-o).rotation _ _ = c + o.rotation _ _
  rw [o.rotation_neg_orientation_eq_neg, ← Real.Angle.coe_neg]
  rfl

end Plane

/-! ### The complex plane -/

attribute [local instance] Complex.finrank_real_complex_fact

/-- The formula in the complex plane with its standard orientation. -/
theorem twist_complex (c : ℂ) (φ : C(ℝ, ℝ)) (z : ℂ) :
    twist Complex.orientation c φ z = c + Complex.exp (φ ‖z - c‖ * Complex.I) * (z - c) := by
  change c + Complex.orientation.rotation (φ ‖z - c‖ : ℝ) (z - c) = _
  rw [Complex.rotation, Real.Angle.toCircle_coe, Circle.coe_exp]

/-- A value, which shows the direction: the twist about `0` which turns the unit circle by a quarter
turn sends `1` to `I`. -/
theorem twist_quarter_turn (φ : C(ℝ, ℝ)) (h : φ 1 = Real.pi / 2) :
    twist Complex.orientation 0 φ 1 = Complex.I := by
  rw [twist_complex, sub_zero, norm_one, h]
  simp [Complex.exp_pi_div_two_mul_I]

/-- In polar coordinates about the centre the twist is `(θ, r) ↦ (θ + φ r, r)`. -/
theorem twist_polar (c : ℂ) (φ : C(ℝ, ℝ)) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    twist Complex.orientation c φ (c + r * Complex.exp (θ * Complex.I)) =
      c + r * Complex.exp ((θ + φ r : ℝ) * Complex.I) := by
  have h : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
  rw [twist_complex, add_sub_cancel_left, h, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- The angle function `r ↦ 2π (r - 1)` on `[1, 2]`, continued by constants. -/
noncomputable def annulusAngle : C(ℝ, ℝ) where
  toFun r := 2 * Real.pi * max 0 (min 1 (r - 1))

/-- The twist map `(θ, t) ↦ (θ + 2π t, t)` of the annulus with the coordinates `θ` and
`t = r - 1`, where `1 ≤ r ≤ 2`, extended by the identity, is a twist of the plane. -/
theorem twist_annulus :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      twist Complex.orientation 0 annulusAngle ((1 + t : ℝ) * Complex.exp (θ * Complex.I)) =
        (1 + t : ℝ) * Complex.exp ((θ + 2 * Real.pi * t : ℝ) * Complex.I)) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 ∨ 2 ≤ ‖z‖ → twist Complex.orientation 0 annulusAngle z = z := by
  constructor
  · intro t ht θ
    have h := twist_polar 0 annulusAngle (r := 1 + t) (by linarith [ht.1]) θ
    have hv : annulusAngle (1 + t) = 2 * Real.pi * t := by
      change 2 * Real.pi * max 0 (min 1 (1 + t - 1)) = _
      rw [add_sub_cancel_left, min_eq_right ht.2, max_eq_right ht.1]
    rwa [zero_add, zero_add, hv] at h
  · intro z hz
    refine (twist_apply_eq_self_iff _ _ _ _).2 (Or.inr ?_)
    rw [sub_zero]
    rcases hz with hz | hz
    · refine ⟨0, ?_⟩
      change 2 * Real.pi * max 0 (min 1 (‖z‖ - 1)) = _
      rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
      simp
    · refine ⟨1, ?_⟩
      change 2 * Real.pi * max 0 (min 1 (‖z‖ - 1)) = _
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      simp

/-! ### Dehn twists and half twists -/

/-- The angle function which is one turn up to the radius `r`, falls smoothly and vanishes from
the radius `s` on. -/
noncomputable def fallingAngle (r s : ℝ) : C(ℝ, ℝ) where
  toFun u := 2 * Real.pi * Surface.AnnulusTwist.profile ((s - u) / (s - r))
  continuous_toFun := continuous_const.mul
    (Surface.AnnulusTwist.contDiff_profile.continuous.comp (by fun_prop))

/-- A twist with a smooth angle function which is a whole number of turns near the centre is
smooth. -/
private theorem contDiff_twist (a : ℂ) {φ : C(ℝ, ℝ)} {r : ℝ} (hr : 0 < r) (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ u < r, ∃ k : ℤ, φ u = k * (2 * Real.pi)) :
    ContDiff ℝ ∞ (twist Complex.orientation a φ) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z a with rfl | hz
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    exact (twist_apply_eq_self_iff _ _ _ _).2 (Or.inr (h _ (mem_ball_iff_norm.1 hw)))
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w - a‖) z :=
      (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hz)
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ((φ ‖w - a‖ : ℝ) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ.contDiffAt.comp z hn)
    rw [show ⇑(twist Complex.orientation a φ) =
      fun w => a + Complex.exp (φ ‖w - a‖ * Complex.I) * (w - a) from funext (twist_complex a φ)]
    exact contDiffAt_const.add
      ((h1.mul contDiffAt_const).cexp.mul (contDiffAt_id.sub contDiffAt_const))

/-- The derivative of such a twist has a positive determinant. -/
private theorem det_fderiv_twist_pos (a : ℂ) {φ : C(ℝ, ℝ)} {r : ℝ} (hr : 0 < r)
    (h : ∀ u < r, ∃ k : ℤ, φ u = k * (2 * Real.pi))
    (hF : ContDiff ℝ ∞ (twist Complex.orientation a φ))
    (hG : ContDiff ℝ ∞ (twist Complex.orientation a (-φ))) (z : ℂ) :
    0 < (fderiv ℝ (twist Complex.orientation a φ) z).det := by
  have hGF (w : ℂ) :
      twist Complex.orientation a (-φ) (twist Complex.orientation a φ w) = w := by
    rw [← twist_add, neg_add_cancel, twist_zero]
    rfl
  have hne (w : ℂ) : (fderiv ℝ (twist Complex.orientation a φ) w).det ≠ 0 := by
    have hc : (fderiv ℝ (twist Complex.orientation a (-φ))
        (twist Complex.orientation a φ w)).comp (fderiv ℝ (twist Complex.orientation a φ) w) =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp w (hG.differentiable (by simp) _) (hF.differentiable (by simp) _),
        show ⇑(twist Complex.orientation a (-φ)) ∘ ⇑(twist Complex.orientation a φ) = id from
          funext hGF, fderiv_id]
    have h1 : LinearMap.det ((fderiv ℝ (twist Complex.orientation a (-φ))
        (twist Complex.orientation a φ w) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
        (fderiv ℝ (twist Complex.orientation a φ) w : ℂ →ₗ[ℝ] ℂ)) =
        LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := congrArg ContinuousLinearMap.det hc
    rw [LinearMap.det_comp, LinearMap.det_id] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have hcont : Continuous fun w => (fderiv ℝ (twist Complex.orientation a φ) w).det :=
    ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp))
  have ha : 0 ≤ (fderiv ℝ (twist Complex.orientation a φ) a).det := by
    have he : ⇑(twist Complex.orientation a φ) =ᶠ[nhds a] id := by
      filter_upwards [Metric.ball_mem_nhds a hr] with w hw
      exact (twist_apply_eq_self_iff _ _ _ _).2 (Or.inr (h _ (mem_ball_iff_norm.1 hw)))
    rw [he.fderiv_eq, fderiv_id]
    change 0 ≤ LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_id]
    exact zero_le_one
  by_contra hz
  obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨z, not_lt.1 hz⟩ ⟨a, ha⟩
  exact hne w hw

open BordismPresentation.Twist in
/-- Dehn twists.  When the angle function falls smoothly from one turn at the radius `r` to zero
at the radius `s`, the twist about `a` is a diffeomorphism of the plane whose mapping class is a
right-handed Dehn twist about the circle with centre `a` and radius `(r + s) / 2`. -/
theorem isDehnTwist_twist (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ f : Surface.diffeoGroup PlanarDomain.planeOrientation (∅ : Set ℂ),
      (f : ℂ ≃ₜ ℂ) = twist Complex.orientation a (fallingAngle r s) ∧
      Surface.IsDehnTwist PlanarDomain.planeOrientation ∅ (Metric.sphere a ((r + s) / 2))
        (QuotientGroup.mk f) := by
  have hsr : 0 < s - r := sub_pos.2 hrs
  -- the band about the circle, the bottom circle being the outer one
  have hn (p : Circle × Icc (0 : ℝ) 1) : ‖band a r s p - a‖ = s - (s - r) * (p.2 : ℝ) := by
    rw [band, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg]
    nlinarith [p.2.2.1, p.2.2.2]
  have hinj : Function.Injective (band a r s) := fun p q h => by
    have h1 : (p.2 : ℝ) = q.2 := by
      have h' := congrArg (fun z => ‖z - a‖) h
      simp only [hn] at h'
      exact mul_left_cancel₀ hsr.ne' (sub_right_injective h')
    have hne : s - (s - r) * (q.2 : ℝ) ≠ 0 := by nlinarith [q.2.2.1, q.2.2.2]
    have h2 : a + (s - (s - r) * (p.2 : ℝ)) • (p.1 : ℂ) =
        a + (s - (s - r) * (q.2 : ℝ)) • (q.1 : ℂ) := h
    rw [h1] at h2
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ hne (add_left_cancel h2)))
      (Subtype.ext h1)
  have hrange {z : ℂ} (h1 : r ≤ ‖z - a‖) (h2 : ‖z - a‖ ≤ s) : z ∈ range (band a r s) := by
    have h0 : 0 < ‖z - a‖ := hr.trans_le h1
    refine ⟨(⟨(‖z - a‖⁻¹ : ℝ) • (z - a), mem_sphere_zero_iff_norm.2 ?_⟩,
      ⟨(s - ‖z - a‖) / (s - r), div_nonneg (by linarith) hsr.le,
        (div_le_one hsr).2 (by linarith)⟩), ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · change a + (s - (s - r) * ((s - ‖z - a‖) / (s - r))) • ((‖z - a‖⁻¹ : ℝ) • (z - a)) = z
      rw [mul_div_cancel₀ _ hsr.ne', sub_sub_cancel, smul_smul, mul_inv_cancel₀ h0.ne', one_smul,
        add_sub_cancel]
  have hsm := contMDiff_band a r s
  have hor := preserves_band a hr hrs
  -- the twist is a diffeomorphism
  have hturn : ∀ u < r, ∃ k : ℤ, fallingAngle r s u = k * (2 * Real.pi) := fun u hu => by
    refine ⟨1, ?_⟩
    change 2 * Real.pi * Surface.AnnulusTwist.profile ((s - u) / (s - r)) = _
    rw [Surface.AnnulusTwist.profile_of_ge, Int.cast_one, one_mul, mul_one]
    rw [le_div_iff₀ hsr]
    linarith
  have hturn' : ∀ u < r, ∃ k : ℤ, (-fallingAngle r s) u = k * (2 * Real.pi) := fun u hu => by
    obtain ⟨k, hk⟩ := hturn u hu
    refine ⟨-k, ?_⟩
    change -(fallingAngle r s u) = _
    rw [hk]
    push_cast
    ring
  have hφ : ContDiff ℝ ∞ (fallingAngle r s) := by
    change ContDiff ℝ ∞ fun u => 2 * Real.pi * Surface.AnnulusTwist.profile ((s - u) / (s - r))
    exact contDiff_const.mul (Surface.AnnulusTwist.contDiff_profile.comp
      ((contDiff_const.sub contDiff_id).div_const _))
  have hF := contDiff_twist a hr hφ hturn
  have hG := contDiff_twist a (φ := -fallingAngle r s) hr hφ.neg hturn'
  have hdet := det_fderiv_twist_pos a hr hturn hF hG
  have hG' : ContDiff ℝ ∞ (twist Complex.orientation a (fallingAngle r s)).symm := by
    convert hG using 1
    funext z
    apply (twist Complex.orientation a (fallingAngle r s)).injective
    rw [Homeomorph.apply_symm_apply, ← twist_add, add_neg_cancel, twist_zero]
    rfl
  have hpres (z : ℂ) : ∃ A : ℂ ≃ₗ[ℝ] ℂ,
      (∀ v, A v = fderiv ℝ (twist Complex.orientation a (fallingAngle r s)) z v) ∧
      Orientation.reindex ℝ ℂ (finCongr (rfl : finrank ℝ ℂ = finrank ℝ ℂ))
        (Orientation.map (Fin (finrank ℝ ℂ)) A PlanarDomain.complexOrientation) =
        PlanarDomain.complexOrientation := by
    obtain ⟨A, hA⟩ : ∃ A : ℂ ≃ₗ[ℝ] ℂ, (A : ℂ →ₗ[ℝ] ℂ) =
        (fderiv ℝ (twist Complex.orientation a (fallingAngle r s)) z : ℂ →ₗ[ℝ] ℂ) :=
      ⟨LinearMap.equivOfDetNeZero
        (fderiv ℝ (twist Complex.orientation a (fallingAngle r s)) z : ℂ →ₗ[ℝ] ℂ) (hdet z).ne',
        LinearMap.ext fun _ => rfl⟩
    refine ⟨A, fun v => DFunLike.congr_fun hA v, ?_⟩
    rw [show finCongr (rfl : finrank ℝ ℂ = finrank ℝ ℂ) = Equiv.refl _ from
      Equiv.ext fun _ => rfl, Orientation.reindex_refl, Equiv.refl_apply]
    refine (Orientation.map_eq_iff_det_pos PlanarDomain.complexOrientation A
      (Fintype.card_fin _)).2 ?_
    rw [hA]
    exact hdet z
  have hmem : twist Complex.orientation a (fallingAngle r s) ∈
      Surface.diffeoGroup PlanarDomain.planeOrientation (∅ : Set ℂ) := by
    repeat' apply And.intro
    all_goals first
      | exact hF.contMDiff
      | exact hG'.contMDiff
      | (simp; done)
      | exact image_empty _
      | exact preimage_empty
      | exact fun _ => Iff.rfl
      | exact fun _ h => absurd h (notMem_empty _)
      | (intro z hz
         simp [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint] at hz
         done)
      | (intro z; exact hdet z)
      | (intro z; simpa [mfderiv_eq_fderiv] using hdet z)
      | (intro z
         simpa [Manifold.Orientation.PreservesAt, PlanarDomain.planeOrientation,
           mfderiv_eq_fderiv] using hdet z)
      | (simp [Homeomorph.preserving, Manifold.Orientation.Preserves,
           Manifold.Orientation.PreservesAt, PlanarDomain.planeOrientation, mfderiv_eq_fderiv,
           hdet] <;> exact hpres)
  refine ⟨⟨_, hmem⟩, rfl, band a r s, ⟨_, hmem⟩,
    (hsm.continuous.isClosedEmbedding hinj).isEmbedding, hsm, hor, disjoint_empty _, ?_,
    fun p => ?_, fun z hz => ?_, rfl⟩
  · ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_sphere_iff_norm, hn, show (p.2 : ℝ) = 1 / 2 from hp]
      ring
    · intro hz
      rw [mem_sphere_iff_norm] at hz
      obtain ⟨p, rfl⟩ := hrange (z := z) (by linarith) (by linarith)
      rw [hn] at hz
      exact ⟨p, mul_left_cancel₀ hsr.ne' (by linarith), rfl⟩
  · change twist Complex.orientation a (fallingAngle r s) (band a r s p) = _
    rw [twist_complex, hn]
    have hv : fallingAngle r s (s - (s - r) * (p.2 : ℝ)) =
        2 * Real.pi * Surface.AnnulusTwist.profile p.2 := by
      change 2 * Real.pi * Surface.AnnulusTwist.profile ((s - (s - (s - r) * (p.2 : ℝ))) /
        (s - r)) = _
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ hsr.ne']
    rw [hv]
    simp only [band, Surface.AnnulusTwist.twist_apply, add_sub_cancel_left, mul_one,
      Circle.coe_mul, Circle.coe_exp, Complex.real_smul]
    ring
  · change twist Complex.orientation a (fallingAngle r s) z = z
    rw [twist_apply_eq_self_iff]
    right
    rcases lt_or_ge ‖z - a‖ r with h | h
    · exact hturn _ h
    · refine ⟨0, ?_⟩
      have h' : s < ‖z - a‖ := not_le.1 fun h' => hz (hrange h h')
      change 2 * Real.pi * Surface.AnnulusTwist.profile ((s - ‖z - a‖) / (s - r)) = _
      rw [Surface.AnnulusTwist.profile_of_le, Int.cast_zero, zero_mul, mul_zero]
      exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hsr.le).trans (by norm_num)

/-- Half twists.  The half twist `σ_i` of the unit disc with its standard punctures is the
restriction of a twist of the plane about the midpoint of two neighbouring punctures, by half a
turn up to half the distance of the punctures. -/
theorem coe_halfTwist (n : ℕ) (i : Fin (n - 1)) :
    ∃ φ : C(ℝ, ℝ), (∀ u ≤ 1 / ((n : ℝ) + 1), φ u = Real.pi) ∧
      (∀ u, 2 / ((n : ℝ) + 1) ≤ u → φ u = 0) ∧ ∀ z : Metric.closedBall (0 : ℂ) 1,
      ((Braid.halfTwist n i).1 z : ℂ) =
        twist Complex.orientation (Braid.standardMid n i) φ z := by
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  refine ⟨⟨fun u => Real.pi * DiscTwist.profile (2 / ((n : ℝ) + 1)) u, ?_⟩, fun u hu => ?_,
    fun u hu => ?_, fun z => ?_⟩
  · unfold DiscTwist.profile
    fun_prop
  · change Real.pi * DiscTwist.profile _ u = _
    rw [DiscTwist.profile_of_le_half hρ (hu.trans_eq (by ring)), mul_one]
  · change Real.pi * DiscTwist.profile _ u = _
    rw [DiscTwist.profile_of_le hρ hu, mul_zero]
  · rw [twist_complex, mul_comm]
    rfl

end Published2.PlaneTwist.Tests
