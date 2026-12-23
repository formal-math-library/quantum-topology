import Canon.Knot.PairLinkingNumber.Sanity
import Canon.Lemmas.Knot.SolidAngleDecay
import Canon.Lemmas.Links3.Knot.SolidAngle
import Canon.Published3.Analysis.MonopolePotential
import Canon.Published3.Knot.SolidAngle

/-!
# Tests for the solid angle of a closed curve

* Every point off a continuously differentiable closed curve is missed by some cone over the curve,
  and every such cone gives the same solid angle.
* The unit circle, seen from the points of its axis and from the points of its plane outside.
* Reversing the curve changes the sign; translations and homotheties change nothing.
* The solid angle is continuous off the curve and tends to zero at infinity, and along a closed
  curve that misses `K` it increases by the linking number.  So the solid angle of a circle has no
  continuous value in the real numbers.
* It is the circulation along the curve of the potential of a magnetic monopole.
-/

namespace Published3.SolidAngleTest

open Set Published3.SolidAngle

variable {K : ℝ → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}

/-- Every point off the curve is missed by a cone over the curve. -/
theorem exists_cone (hK : ContDiff ℝ 1 K) (hx : ∀ t, K t ≠ x) : ∃ p, ∀ t, x ∉ segment ℝ p (K t) :=
  exists_apex hK hx

/-- The solid angle can be computed with any cone over the curve that misses the point. -/
theorem eq_cone (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi))
    {p : EuclideanSpace ℝ (Fin 3)} (h : ∀ t, x ∉ segment ℝ p (K t)) :
    solidAngle K x = ((∫ t in (0 : ℝ)..2 * Real.pi, ∫ r in (0 : ℝ)..1,
      Manifold.solidAngleForm (p + r • (K t - p) - x) ![K t - p, r • deriv K t] : ℝ) :
        UnitAddCircle) :=
  solidAngle_eq_cone hK hp h

/-- At the points of the curve the value is `0`. -/
theorem of_mem (t : ℝ) : solidAngle K (K t) = 0 := by
  rw [solidAngle, dif_neg]
  rintro ⟨p, h⟩
  exact h t (right_mem_segment ℝ _ _)

/-- Translations and homotheties do not change the solid angle. -/
theorem similarity (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi)) {a : ℝ}
    (ha : 0 < a) (c : EuclideanSpace ℝ (Fin 3)) :
    solidAngle (fun t => a • K t + c) (a • x + c) = solidAngle K x := by
  by_cases hx : ∃ t, K t = x
  · obtain ⟨t, rfl⟩ := hx
    exact (of_mem (K := fun t => a • K t + c) t).trans (of_mem t).symm
  obtain ⟨p, hpx⟩ := exists_cone hK (not_exists.1 hx)
  have hs (u v : EuclideanSpace ℝ (Fin 3)) : a • u + c - (a • v + c) = a • (u - v) := by
    rw [add_sub_add_right_eq_sub, smul_sub]
  have hpx' (t : ℝ) : a • x + c ∉ segment ℝ (a • p + c) (a • K t + c) := by
    rw [notMem_segment_iff, hs, hs, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg ha.le]
    have := mul_pos (mul_pos ha ha) (notMem_segment_iff.1 (hpx t))
    linarith
  rw [eq_cone (K := fun t => a • K t + c) ((hK.const_smul a).add contDiff_const)
    (fun t => by simp only [hp t]) hpx', eq_cone hK hp hpx]
  have key (t r : ℝ) : Manifold.solidAngleForm
      (a • p + c + r • (a • K t + c - (a • p + c)) - (a • x + c))
      ![a • K t + c - (a • p + c), r • deriv (fun t => a • K t + c) t] =
        Manifold.solidAngleForm (p + r • (K t - p) - x) ![K t - p, r • deriv K t] := by
    have he : a • p + c + r • (a • K t + c - (a • p + c)) - (a • x + c) =
        a • (p + r • (K t - p) - x) := by
      rw [hs]
      module
    rw [he, hs, deriv_add_const, deriv_fun_const_smul _ (hK.differentiable one_ne_zero t),
      smul_comm r a, Manifold.SolidAngle.apply_smul _ _ _ ha]
  simp only [key]

/-- The unit circle is a smooth curve. -/
theorem contDiff_circle :
    ContDiff ℝ 1 fun t => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) :=
  Knot.contDiff_unknotCurve.of_le (by exact_mod_cast le_top)

/-- The velocity of the unit circle. -/
theorem deriv_circle (t : ℝ) :
    deriv (fun t => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) t =
      !₂[-Real.sin t, Real.cos t, 0] := by
  have h := (Knot.hasDerivAt_xyCircle 0 t).deriv
  rwa [← Knot.unknotCurve_eq_xyCircle] at h

/-- The unit circle seen from the point `(0, 0, -h)` of its axis: the disc bounded by the circle
is a cap of the sphere of directions with the area `2π (1 - cos θ)`, where `cos θ = h / √(1 + h²)`.
For `h = 0` it is half of the sphere. -/
theorem circle_axis (h : ℝ) :
    solidAngle (fun t => !₂[Real.cos t, Real.sin t, 0]) !₂[0, 0, -h] =
      (((1 - h / Real.sqrt (1 + h ^ 2)) / 2 : ℝ) : UnitAddCircle) := by
  rw [solidAngle_eq contDiff_circle fun t => by simp, solidAngleAt_circle]

/-- Seen from the point `(0, 0, -3/4)` below the unit circle, the disc covers a fifth of the sphere
of directions. -/
theorem circle_below : solidAngle (fun t => !₂[Real.cos t, Real.sin t, 0]) !₂[0, 0, -(3 / 4)] =
    ((1 / 5 : ℝ) : UnitAddCircle) := by
  rw [circle_axis]
  congr 1
  rw [show (1 : ℝ) + (3 / 4) ^ 2 = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The same for a unit circle with any centre, whose parametrization starts at any point. -/
theorem circle_below_translate (c : EuclideanSpace ℝ (Fin 3)) :
    solidAngle (fun t => !₂[Real.cos t, Real.sin t, 0] + c) (!₂[0, 0, -(3 / 4)] + c) =
      ((1 / 5 : ℝ) : UnitAddCircle) := by
  rw [← circle_below]
  have h := similarity contDiff_circle (fun t => by simp) (x := !₂[0, 0, -(3 / 4)]) one_pos c
  simpa only [one_smul] using h

/-- The unit circle seen from a point of its plane outside the disc has the solid angle `0`. -/
theorem circle_outside {a : ℝ} (ha : 1 < a) :
    solidAngle (fun t => !₂[Real.cos t, Real.sin t, 0]) !₂[a, 0, 0] = 0 := by
  have hc (t : ℝ) : !₂[a, 0, 0] ∉
      segment ℝ (0 : EuclideanSpace ℝ (Fin 3)) !₂[Real.cos t, Real.sin t, 0] := by
    rintro ⟨u, v, hu, hv, huv, h⟩
    have h0 : v * Real.cos t = a := by simpa using congrArg (fun y => y 0) h
    nlinarith [Real.cos_le_one t]
  rw [eq_cone contDiff_circle (fun t => by simp) hc]
  have h0 (t r : ℝ) : Manifold.solidAngleForm ((0 : EuclideanSpace ℝ (Fin 3)) +
      r • (!₂[Real.cos t, Real.sin t, 0] - 0) - !₂[a, 0, 0])
      ![!₂[Real.cos t, Real.sin t, 0] - 0,
        r • deriv (fun t => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) t] = 0 := by
    rw [Manifold.SolidAngle.apply_eq_det, deriv_circle]
    simp [Matrix.det_fin_three]
  simp only [h0, intervalIntegral.integral_zero, AddCircle.coe_zero]

/-- Reversing the curve changes the sign of the solid angle. -/
theorem reverse (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi)) :
    solidAngle (fun t => K (-t)) x = -solidAngle K x := by
  by_cases hx : ∃ t, K t = x
  · obtain ⟨t, rfl⟩ := hx
    have h := of_mem (K := fun t => K (-t)) (-t)
    rw [neg_neg] at h
    rw [h, of_mem, neg_zero]
  obtain ⟨p, hpx⟩ := exists_cone hK (not_exists.1 hx)
  rw [eq_cone (K := fun t => K (-t)) (hK.comp contDiff_neg)
    (fun t => by
      beta_reduce
      rw [neg_add, ← sub_eq_add_neg, hp.sub_eq]) fun t => hpx (-t),
    eq_cone hK hp hpx, ← AddCircle.coe_neg]
  congr 1
  set F : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..1,
    Manifold.solidAngleForm (p + r • (K t - p) - x) ![K t - p, r • deriv K t] with hF
  have hFp : Function.Periodic F (2 * Real.pi) := fun t => by
    have h : deriv K (t + 2 * Real.pi) = deriv K t := by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · t) (funext hp)
    simp only [hF, hp t, h]
  have h (t : ℝ) : ∫ r in (0 : ℝ)..1, Manifold.solidAngleForm (p + r • (K (-t) - p) - x)
      ![K (-t) - p, r • deriv (fun t => K (-t)) t] = -F (-t) := by
    rw [hF, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [Manifold.SolidAngle.apply_eq_det, deriv_comp_neg, Matrix.det_fin_three]
    simp
    ring
  simp only [h, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_neg, neg_zero, neg_inj]
  have h2 := hFp.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rwa [neg_add_cancel, zero_add] at h2

/-- The solid angle is continuous on the complement of the curve. -/
theorem continuousOn (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi)) :
    ContinuousOn (solidAngle K) (range K)ᶜ := by
  have h := (AddCircle.homeomorphAddCircle (4 * Real.pi) 1 (by positivity)
    one_ne_zero).continuous.comp_continuousOn (Knot.continuousOn_solidAngleAt hK hp)
  exact h.congr fun x _ => solidAngle_eq hK hp x

/-- Along a closed curve `γ` that misses `K` the solid angle increases by the linking number of the
two curves. -/
theorem increase_eq_lk (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi))
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ)
    (hγp : Function.Periodic γ (2 * Real.pi)) (hne : ∀ s t, K s ≠ γ t) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ t, (F t : UnitAddCircle) = solidAngle K (γ t)) ∧
      F (2 * Real.pi) - F 0 = Knot.lk K γ := by
  obtain ⟨F, hF, hFK, hF2⟩ := Knot.exists_lift_solidAngleAt hK hp hγ hne
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (Knot.solidAngleAt K (γ 0))
  refine ⟨fun t => (F t + c) * ((4 * Real.pi)⁻¹ * 1), by fun_prop, fun t => ?_, ?_⟩
  · rw [solidAngle_eq hK hp, ← AddCircle.equivAddCircle_apply_mk (4 * Real.pi) 1 (by positivity)
      one_ne_zero, AddCircle.coe_add, hFK]
    congr 1
    rw [add_assoc]
    convert add_zero _
    exact neg_add_eq_zero.2 hc.symm
  · obtain ⟨k, hk⟩ := Knot.exists_int_linkingIntegral hK hγ hp hγp hne
    have h4 : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [Knot.lk, Knot.integral_det_eq_linkingIntegral, hk, mul_div_cancel_left₀ _ h4,
      round_intCast, ← sub_mul, add_sub_add_right_eq_sub, hF2, hk]
    field_simp

/-- The solid angle tends to zero at infinity. -/
theorem tendsto_cocompact (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi)) :
    Filter.Tendsto (solidAngle K) (Filter.cocompact _) (nhds 0) := by
  have h := (AddCircle.homeomorphAddCircle (4 * Real.pi) 1 (by positivity)
    one_ne_zero).continuous.tendsto 0
  rw [show AddCircle.homeomorphAddCircle (4 * Real.pi) 1 (by positivity) one_ne_zero 0 = 0 from
    map_zero (AddCircle.equivAddCircle (4 * Real.pi) 1 (by positivity) one_ne_zero)] at h
  exact (h.comp (Knot.tendsto_solidAngleAt_cocompact hK hp)).congr fun x =>
    (solidAngle_eq hK hp x).symm

/-- The solid angle of the unit circle has no continuous real value on the complement of the
circle. -/
theorem not_exists_real_circle : ¬∃ F : EuclideanSpace ℝ (Fin 3) → ℝ,
    ContinuousOn F (range fun t => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)))ᶜ ∧
      ∀ x, (F x : UnitAddCircle) = solidAngle (fun t => !₂[Real.cos t, Real.sin t, 0]) x := by
  rintro ⟨F, hF, hFx⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[1 + Real.cos t, 0, Real.sin t]
  have hγ : ContDiff ℝ 1 γ := contDiff_euclidean.2 fun i => by fin_cases i <;> simp [γ] <;> fun_prop
  have hγp : Function.Periodic γ (2 * Real.pi) := fun t => by simp [γ]
  have hne (s t : ℝ) : !₂[Real.cos s, Real.sin s, 0] ≠ γ t := fun h => by
    have h0 : Real.cos s = 1 + Real.cos t := congrArg (fun x => x 0) h
    have h1 : Real.sin s = 0 := congrArg (fun x => x 1) h
    have h2 : 0 = Real.sin t := congrArg (fun x => x 2) h
    have h3 := Real.sin_sq_add_cos_sq s
    have h4 := Real.sin_sq_add_cos_sq t
    rw [h1, h0] at h3
    rw [← h2] at h4
    rw [show Real.cos t = -1 / 2 by linarith] at h4
    norm_num at h4
  obtain ⟨G, hG, hGc, hG2⟩ := increase_eq_lk contDiff_circle (fun t => by simp) hγ hγp hne
  have h := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 1) isPreconnected_univ (f := fun t => F (γ t))
    (hF.comp_continuous hγ.continuous fun t ⟨s, hs⟩ => hne s t hs).continuousOn hG.continuousOn
    (c := 0) (fun t _ => by rw [hFx, hGc, sub_self]) (mem_univ (2 * Real.pi)) (mem_univ 0)
  have h0 : γ (2 * Real.pi) = γ 0 := by simpa using hγp 0
  rw [Knot.LkSanity.lk_hopf] at hG2
  simp only [h0] at h
  norm_num at hG2
  linarith

/-- The solid angle is the circulation along the curve of the potential of a magnetic monopole at
the point, divided by `4π`, if the string of the potential misses the curve. -/
theorem eq_circulation (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi))
    {p : EuclideanSpace ℝ (Fin 3)} (h : ∀ t, x ∉ segment ℝ p (K t)) :
    solidAngle K x = (((4 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
      inner ℝ (monopolePotential (p - x) (K t - x)) (deriv K t) : ℝ) : UnitAddCircle) := by
  rw [solidAngle_eq_cone hK hp h, cone_eq_monopole h]
  congr 2
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hpx : ‖p - x‖ ≠ 0 := norm_ne_zero_iff.2 fun e => h 0 (by
    rw [sub_eq_zero.1 e]
    exact left_mem_segment ℝ _ _)
  have h1 : ‖K t - x‖ + ‖p - x‖⁻¹ * inner ℝ (p - x) (K t - x) =
      ‖p - x‖⁻¹ * (‖p - x‖ * ‖K t - x‖ + inner ℝ (p - x) (K t - x)) := by
    field_simp
  simp only [GaussLinking.monopole]
  rw [← map_smul, Knot.sqrt_dot3_coords3_eq_norm, dot3_coords3, real_inner_smul_left, h1,
    monopolePotential, real_inner_smul_left]
  have h2 : GaussLinking.det3 (Knot.coords3 (‖p - x‖⁻¹ • (p - x))) (Knot.coords3 (K t - x))
      (Knot.coords3 (deriv K t)) = ‖p - x‖⁻¹ * inner ℝ
        (WithLp.toLp 2 (crossProduct ⇑(p - x) ⇑(K t - x)) : EuclideanSpace ℝ (Fin 3))
          (deriv K t) := by
    simp only [GaussLinking.det3, Knot.coords3_apply, PiLp.inner_apply, Fin.sum_univ_three,
      cross_apply]
    simp
    ring
  rw [h2]
  field_simp

end Published3.SolidAngleTest
