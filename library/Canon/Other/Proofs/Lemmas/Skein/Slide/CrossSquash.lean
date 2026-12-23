import Canon.Other.Proofs.Lemmas.Skein.Slide.RadialPush

/-!
# Squashing the punctured torus into a thin cross

The punctured torus embeds, preserving orientation, into the neighbourhood of width `3ρ/2` of the
union of the two axes. Radially from the puncture it is pushed beyond the circle of radius `12/5`
without moving the strips `|θᵢ| ≤ 1/2`; each angle is then squeezed by `squeeze ρ`. Every square
`[mπ, (m+1)π] × [nπ, (n+1)π]` is carried into itself.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter

namespace Canon.Skein.Torus

/-- The angles seen from the puncture. -/
def centred (v : ℝ × ℝ) : ℝ × ℝ := (wrap (v.1 - π), wrap (v.2 - π))

lemma centred_add_int (v : ℝ × ℝ) (m n : ℤ) :
    centred (v + (m * (2 * π), n * (2 * π))) = centred v := by
  simp only [centred, Prod.fst_add, Prod.snd_add, add_sub_right_comm, wrap_add_int]

lemma centred_eq_iff {v w : ℝ × ℝ} : centred v = centred w ↔ angleMap 1 v = angleMap 1 w := by
  rw [angleMap_one_eq_iff]
  simp only [centred, Prod.ext_iff, wrap_eq_wrap_iff, sub_eq_iff_eq_add, add_right_comm,
    sub_add_cancel]

lemma centred_ne_zero {v : ℝ × ℝ} (hv : angleMap 1 v ∈ punctured) : centred v ≠ 0 := fun h => by
  refine hv (show angleMap 1 v = puncture from ?_)
  rw [puncture_eq_angleMap, ← centred_eq_iff, h]
  simp [centred, wrap_eq_self (θ := 0) ⟨neg_neg_of_pos pi_pos, pi_pos.le⟩, Prod.zero_eq_mk]

/-- The radial push of the plane of angles away from the lifts of the puncture. -/
def outward (v : ℝ × ℝ) : ℝ × ℝ := v + (radial (centred v) - centred v)

lemma outward_add_int (v : ℝ × ℝ) (m n : ℤ) :
    outward (v + (m * (2 * π), n * (2 * π))) = outward v + (m * (2 * π), n * (2 * π)) := by
  simp only [outward, centred_add_int]
  abel

lemma centred_outward {v : ℝ × ℝ} (h : centred v ≠ 0) :
    centred (outward v) = radial (centred v) := by
  obtain ⟨a, ha⟩ := exists_eq_wrap_add (v.1 - π)
  obtain ⟨b, hb⟩ := exists_eq_wrap_add (v.2 - π)
  set u := centred v with hu
  have e₁ : (outward v).1 - π = (radial u).1 + a * (2 * π) := by
    simp only [outward, ← hu, Prod.fst_add, Prod.fst_sub]
    rw [show u.1 = wrap (v.1 - π) from rfl]; linarith
  have e₂ : (outward v).2 - π = (radial u).2 + b * (2 * π) := by
    simp only [outward, ← hu, Prod.snd_add, Prod.snd_sub]
    rw [show u.2 = wrap (v.2 - π) from rfl]; linarith
  show ((wrap ((outward v).1 - π), wrap ((outward v).2 - π)) : ℝ × ℝ) = _
  rw [e₁, e₂, wrap_add_int, wrap_add_int, wrap_eq_self (radial_fst_mem h (wrap_mem _)),
    wrap_eq_self (radial_snd_mem h (wrap_mem _))]

lemma outward_eq_self {v : ℝ × ℝ} (h : 13 / 5 ≤ radius (centred v)) : outward v = v := by
  rw [outward, radial_of_le h, sub_self, add_zero]

lemma le_abs_centred {θ : ℝ} (h : |θ| ≤ 1 / 2) : 13 / 5 ≤ |wrap (θ - π)| := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  by_cases h0 : 0 < θ
  · rw [wrap_eq_self ⟨by linarith, by linarith [pi_gt_three]⟩,
      abs_of_nonpos (by linarith [pi_gt_three])]
    linarith [pi_gt_d2]
  · rw [show θ - π = θ + π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring, wrap_add_int,
      wrap_eq_self ⟨by linarith [pi_gt_three], by linarith⟩,
      abs_of_nonneg (by linarith [pi_gt_three])]
    linarith [pi_gt_d2]

lemma outward_eventuallyEq_id {v : ℝ × ℝ} (h : (centred v).1 = π ∨ (centred v).2 = π) :
    outward =ᶠ[𝓝 v] id := by
  have hc : (13 / 5 : ℝ) < π := by linarith [pi_gt_three]
  rcases h with h | h
  · filter_upwards [((continuous_fst.sub continuous_const).tendsto v).eventually
      (eventually_lt_abs_wrap h hc)] with x hx
    exact outward_eq_self (hx.le.trans (abs_fst_le_radius (centred x)))
  · filter_upwards [((continuous_snd.sub continuous_const).tendsto v).eventually
      (eventually_lt_abs_wrap h hc)] with x hx
    exact outward_eq_self (hx.le.trans (abs_snd_le_radius (centred x)))

lemma outward_eventuallyEq {v : ℝ × ℝ} (h : ¬((centred v).1 = π ∨ (centred v).2 = π)) :
    outward =ᶠ[𝓝 v] fun x => v - centred v + radial (x - (v - centred v)) := by
  simp only [not_or] at h
  filter_upwards [((continuous_fst.sub continuous_const).tendsto v).eventually
      (wrap_eventuallyEq h.1), ((continuous_snd.sub continuous_const).tendsto v).eventually
      (wrap_eventuallyEq h.2)] with x h₁ h₂
  simp only [Pi.sub_apply] at h₁ h₂
  have e : centred x = x - (v - centred v) := by
    refine Prod.ext ?_ ?_
    · show wrap (x.1 - π) = x.1 - (v.1 - wrap (v.1 - π))
      rw [h₁]; ring
    · show wrap (x.2 - π) = x.2 - (v.2 - wrap (v.2 - π))
      rw [h₂]; ring
  rw [outward, e]
  abel

lemma contDiffAt_outward {v : ℝ × ℝ} (h : centred v ≠ 0) : ContDiffAt ℝ ∞ outward v := by
  by_cases hb : (centred v).1 = π ∨ (centred v).2 = π
  · exact contDiffAt_id.congr_of_eventuallyEq (outward_eventuallyEq_id hb)
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (outward_eventuallyEq hb)
    refine contDiffAt_const.add (ContDiffAt.comp v (g := radial) ?_
      (contDiff_id.contDiffAt.sub contDiff_const.contDiffAt))
    simpa using contDiffAt_radial h

lemma exists_hasFDerivAt_outward {v : ℝ × ℝ} (h : centred v ≠ 0) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt outward L v ∧ 0 < LinearMap.det L.toLinearMap := by
  by_cases hb : (centred v).1 = π ∨ (centred v).2 = π
  · exact ⟨ContinuousLinearMap.id ℝ _,
      (hasFDerivAt_id v).congr_of_eventuallyEq (outward_eventuallyEq_id hb), by simp⟩
  · obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_radial h
    refine ⟨L, HasFDerivAt.congr_of_eventuallyEq ?_ (outward_eventuallyEq hb), hdet⟩
    rw [← show v - (v - centred v) = centred v by abel] at hL
    exact ((hL.comp v ((hasFDerivAt_id v).sub_const (v - centred v))).congr_fderiv
      (L.comp_id)).const_add (v - centred v)

variable {ρ : ℝ}

/-- The squash of the punctured torus in angles. -/
def crossLift (ρ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (squeeze ρ (outward v).1, squeeze ρ (outward v).2)

lemma crossLift_add_int (ρ : ℝ) (v : ℝ × ℝ) (m n : ℤ) :
    crossLift ρ (v + (m * (2 * π), n * (2 * π))) =
      crossLift ρ v + (m * (2 * π), n * (2 * π)) := by
  simp only [crossLift, outward_add_int, Prod.fst_add, Prod.snd_add, squeeze_add_int,
    Prod.mk_add_mk]

lemma crossLift_periodic (ρ : ℝ) (v : ℝ × ℝ) (m n : ℤ) :
    angleMap 1 (crossLift ρ (v + (m * (2 * π), n * (2 * π)))) = angleMap 1 (crossLift ρ v) := by
  rw [crossLift_add_int, angleMap_one_add]

lemma crossLift_of_abs_fst_le {v : ℝ × ℝ} (h : |v.1| ≤ 1 / 2) :
    crossLift ρ v = (ρ * v.1, squeeze ρ v.2) := by
  rw [crossLift, outward_eq_self ((le_abs_centred h).trans (abs_fst_le_radius (centred v))),
    squeeze_of_abs_le (by linarith)]

lemma crossLift_of_abs_snd_le {v : ℝ × ℝ} (h : |v.2| ≤ 1 / 2) :
    crossLift ρ v = (squeeze ρ v.1, ρ * v.2) := by
  rw [crossLift, outward_eq_self ((le_abs_centred h).trans (abs_snd_le_radius (centred v))),
    squeeze_of_abs_le (θ := v.2) (by linarith)]

lemma crossLift_injective_mod (hρ : 0 < ρ) (hρ' : ρ ≤ 1) {v w : ℝ × ℝ}
    (hv : angleMap 1 v ∈ punctured) (hw : angleMap 1 w ∈ punctured)
    (h : angleMap 1 (crossLift ρ v) = angleMap 1 (crossLift ρ w)) :
    angleMap 1 v = angleMap 1 w := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 h
  have ho : angleMap 1 (outward v) = angleMap 1 (outward w) :=
    angleMap_one_eq_iff.2 ⟨⟨m, (squeeze_eq_add_int_iff hρ hρ').1 hm⟩,
      n, (squeeze_eq_add_int_iff hρ hρ').1 hn⟩
  rw [← centred_eq_iff, centred_outward (centred_ne_zero hv),
    centred_outward (centred_ne_zero hw)] at ho
  exact centred_eq_iff.1 (radial_injOn (centred_ne_zero hv) (centred_ne_zero hw) ho)

lemma contDiffAt_crossLift {v : ℝ × ℝ} (hv : angleMap 1 v ∈ punctured) :
    ContDiffAt ℝ ∞ (crossLift ρ) v :=
  ((contDiff_squeeze ρ).contDiffAt.comp v
      (contDiffAt_fst.comp v (contDiffAt_outward (centred_ne_zero hv)))).prodMk
    ((contDiff_squeeze ρ).contDiffAt.comp v
      (contDiffAt_snd.comp v (contDiffAt_outward (centred_ne_zero hv))))

lemma exists_hasFDerivAt_crossLift (hρ : 0 < ρ) (hρ' : ρ ≤ 1) {v : ℝ × ℝ}
    (hv : angleMap 1 v ∈ punctured) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (crossLift ρ) L v ∧ 0 < LinearMap.det L.toLinearMap := by
  obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_outward (centred_ne_zero hv)
  set M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (deriv (squeeze ρ) (outward v).1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv (squeeze ρ) (outward v).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) with hM
  have hs : ∀ x, HasDerivAt (squeeze ρ) (deriv (squeeze ρ) x) x :=
    fun x => ((contDiff_squeeze ρ).differentiable (by simp) x).hasDerivAt
  have hm : HasFDerivAt (fun x : ℝ × ℝ => (squeeze ρ x.1, squeeze ρ x.2)) M (outward v) :=
    ((hs _).comp_hasFDerivAt _ hasFDerivAt_fst).prodMk
      ((hs _).comp_hasFDerivAt _ hasFDerivAt_snd)
  refine ⟨M.comp L, hm.comp v hL, ?_⟩
  rw [show (M.comp L).toLinearMap = M.toLinearMap.comp L.toLinearMap from rfl, LinearMap.det_comp]
  refine mul_pos ?_ hdet
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hM, Module.Basis.finTwoProd]
  exact mul_pos (deriv_squeeze_pos hρ hρ' _) (deriv_squeeze_pos hρ hρ' _)

/-- The points of the torus within `δ` of the union of the two axes. -/
def cross (δ : ℝ) : Set Torus := angleMap 1 '' {v | |v.1| < δ ∨ |v.2| < δ}

lemma angleMap_crossLift_mem_cross (hρ : 0 < ρ) {v : ℝ × ℝ} (hv : angleMap 1 v ∈ punctured) :
    angleMap 1 (crossLift ρ v) ∈ cross (3 * ρ / 2) := by
  set x := outward v with hx
  have h0 := centred_ne_zero hv
  have hlow : 12 / 5 < radius (centred x) := by
    rw [hx, centred_outward h0, radius_radial h0]
    exact lt_push (radius_pos h0)
  have hbig : 169 / 100 ≤ |wrap (x.1 - π)| ∨ 169 / 100 ≤ |wrap (x.2 - π)| := by
    by_contra hne
    simp only [not_or, not_le] at hne
    have hsq : radius (centred x) ^ 2 = wrap (x.1 - π) ^ 2 + wrap (x.2 - π) ^ 2 :=
      sq_radius (centred x)
    have hN : (12 / 5 : ℝ) ^ 2 < radius (centred x) ^ 2 :=
      pow_lt_pow_left₀ hlow (by norm_num) two_ne_zero
    have ha : wrap (x.1 - π) ^ 2 ≤ (169 / 100) ^ 2 :=
      sq_le_sq' (abs_lt.1 hne.1).1.le (abs_lt.1 hne.1).2.le
    have hb : wrap (x.2 - π) ^ 2 ≤ (169 / 100) ^ 2 :=
      sq_le_sq' (abs_lt.1 hne.2).1.le (abs_lt.1 hne.2).2.le
    linarith
  have near : ∀ t : ℝ, 169 / 100 ≤ |wrap (t - π)| → ∃ n : ℤ, |t - n * (2 * π)| < 3 / 2 := by
    intro t ht
    obtain ⟨k, hk⟩ := exists_eq_wrap_add (t - π)
    obtain ⟨w₁, w₂⟩ := wrap_mem (t - π)
    rcases le_abs'.1 ht with h | h
    · exact ⟨k, by rw [abs_lt]; constructor <;> linarith [pi_lt_d2]⟩
    · exact ⟨k + 1, by push_cast; rw [abs_lt]; constructor <;> linarith [pi_lt_d2]⟩
  have small : ∀ (t : ℝ) (n : ℤ), |t - n * (2 * π)| < 3 / 2 →
      |squeeze ρ t - n * (2 * π)| < 3 * ρ / 2 := by
    intro t n h
    have e : squeeze ρ t = ρ * (t - n * (2 * π)) + n * (2 * π) := by
      rw [← squeeze_of_abs_le (ρ := ρ) h.le, ← squeeze_add_int, sub_add_cancel]
    rw [e, add_sub_cancel_right, abs_mul, abs_of_pos hρ]
    nlinarith
  rcases hbig with h | h
  · obtain ⟨n, hn⟩ := near _ h
    exact ⟨crossLift ρ v + (((-n : ℤ) : ℝ) * (2 * π), ((0 : ℤ) : ℝ) * (2 * π)),
      Or.inl (by simpa [crossLift, ← hx, ← sub_eq_add_neg] using small _ _ hn),
      angleMap_one_add _ _ _⟩
  · obtain ⟨n, hn⟩ := near _ h
    exact ⟨crossLift ρ v + (((0 : ℤ) : ℝ) * (2 * π), ((-n : ℤ) : ℝ) * (2 * π)),
      Or.inr (by simpa [crossLift, ← hx, ← sub_eq_add_neg] using small _ _ hn),
      angleMap_one_add _ _ _⟩

/-- The squash of the punctured torus into a thin cross. -/
def crossSquash (ρ : ℝ) (z : punctured) : Torus := descend (crossLift ρ) z

lemma crossSquash_eq (ρ : ℝ) {z : punctured} {v : ℝ × ℝ} (h : (z : Torus) = angleMap 1 v) :
    crossSquash ρ z = angleMap 1 (crossLift ρ v) := by
  rw [crossSquash, h, descend_angleMap (crossLift_periodic ρ)]

lemma exists_punctured_angles (z : punctured) :
    ∃ v, angleMap 1 v = (z : Torus) ∧ angleMap 1 v ∈ punctured :=
  ⟨_, angleMap_one_arg z, by rw [angleMap_one_arg]; exact z.2⟩

lemma contMDiff_crossSquash (ρ : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (crossSquash ρ) := fun z => by
  obtain ⟨v, hv, hv'⟩ := exists_punctured_angles z
  refine ContMDiffAt.comp z ?_ (contMDiff_subtype_val (U := punctured)).contMDiffAt
  rw [← hv]
  exact contMDiffAt_descend (crossLift_periodic ρ) (contDiffAt_crossLift hv')

lemma crossSquash_injective (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    Function.Injective (crossSquash ρ) := fun z w h => by
  obtain ⟨v, hv, hv'⟩ := exists_punctured_angles z
  obtain ⟨x, hx, hx'⟩ := exists_punctured_angles w
  rw [crossSquash_eq ρ hv.symm, crossSquash_eq ρ hx.symm] at h
  exact Subtype.ext (hv ▸ hx ▸ crossLift_injective_mod hρ hρ' hv' hx' h)

lemma isOrientationPreserving_crossSquash (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    IsOrientationPreserving puncturedOrientation orientation (crossSquash ρ) := fun z => by
  obtain ⟨v, hv, hv'⟩ := exists_punctured_angles z
  obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_crossLift hρ hρ' hv'
  have hd := contDiffAt_crossLift (ρ := ρ) hv'
  have h := preservesOrientationAt_descend (crossLift_periodic ρ) hd hL hdet
  have hs := contMDiffAt_descend (crossLift_periodic ρ) hd
  rw [hv] at h hs
  exact PreservesOrientationAt.comp h (orientation.isOrientationPreserving_comap _ _ _ z)
    (hs.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

/-- The squash reparametrises the longitude. -/
lemma crossSquash_x₁ (ρ t : ℝ) :
    crossSquash ρ (x₁ t) = angleMap 1 (squeeze ρ (2 * π * t), 0) := by
  rw [crossSquash_eq ρ (coe_x₁ t), crossLift_of_abs_snd_le (by norm_num), mul_zero]

/-- The squash reparametrises the meridian. -/
lemma crossSquash_x₂ (ρ t : ℝ) :
    crossSquash ρ (x₂ t) = angleMap 1 (0, squeeze ρ (2 * π * t)) := by
  rw [crossSquash_eq ρ (coe_x₂ t), crossLift_of_abs_fst_le (by norm_num), mul_zero]

/-- The squash takes its values in the cross of width `3ρ/2`. -/
theorem range_crossSquash_subset (hρ : 0 < ρ) : range (crossSquash ρ) ⊆ cross (3 * ρ / 2) := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨v, hv, hv'⟩ := exists_punctured_angles z
  rw [crossSquash_eq ρ hv.symm]
  exact angleMap_crossLift_mem_cross hρ hv'

end Canon.Skein.Torus
