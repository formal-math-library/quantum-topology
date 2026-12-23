import Canon.Other.Proofs.Lemmas.Manifold.LinearSphereClass
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SegmentMeridian
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology

/-!
# The class of a meridian of a point of a surface

Two anticlockwise meridians of one point of a set on an oriented surface are homologous off the
set: in the plane of one the other is, near the point, a linear map of positive determinant.

## Main results

* `Canon.IsPointMeridian.loopHomologyClass_eq`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open SegmentMeridian

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The unit vectors of the plane along the circle. -/
private def circleSphere : C(Circle, sphere (0 : E2) 1) :=
  ⟨fun w => ⟨circleVector w, mem_sphere_zero_iff_norm.2 (norm_circleVector w)⟩,
    continuous_circleVector.subtype_mk _⟩

/-- Near a simple zero with positive determinant a map of the plane runs small circles about the
origin as the circles run. -/
private theorem exists_homotopic_circle {h : E2 → E2} {A : E2 →L[ℝ] E2} (hA : 0 < A.det)
    (h0 : h 0 = 0) (hd : HasFDerivAt h A 0) {V : Set E2} (hV : V ∈ 𝓝 (0 : E2))
    (hc : ContinuousOn h V) :
    ∃ ρ > 0, ρ ≤ 1 ∧ closedBall 0 ρ ⊆ V ∧ ∃ f : C(Circle, {v : E2 // v ≠ 0}),
      (∀ w, (f w : E2) = h (ρ • circleVector w)) ∧
        f.Homotopic ((sphereToPunctured 2).comp circleSphere) := by
  obtain ⟨L, rfl⟩ : ∃ L : E2 ≃L[ℝ] E2, (L : E2 →L[ℝ] E2) = A :=
    ⟨(LinearMap.equivOfDetNeZero A.toLinearMap hA.ne').toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨c, hc0, hbound⟩ : ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖L v‖ :=
    ⟨(‖(L.symm : E2 →L[ℝ] E2)‖ + 1)⁻¹, by positivity, fun v => by
      rw [inv_mul_le_iff₀ (by positivity)]
      calc ‖v‖ = ‖(L.symm : E2 →L[ℝ] E2) (L v)‖ := by simp
        _ ≤ ‖(L.symm : E2 →L[ℝ] E2)‖ * ‖L v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖(L.symm : E2 →L[ℝ] E2)‖ + 1) * ‖L v‖ := by gcongr; linarith⟩
  have hev : ∀ᶠ x in 𝓝 (0 : E2), ‖h x - L x‖ ≤ c / 2 * ‖x‖ := by
    filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.1 hd).def (half_pos hc0)] with x hx
    simpa [h0] using hx
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hev hV)
  set ρ := min ε 1
  have hρ : 0 < ρ := lt_min hε one_pos
  have hsub : closedBall (0 : E2) ρ ⊆ closedBall 0 ε :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hmem : ∀ w : Circle, ρ • circleVector w ∈ closedBall (0 : E2) ρ := fun w => by
    simp [norm_smul, norm_circleVector, abs_of_pos hρ]
  have hne : ∀ (u : unitInterval) (w : Circle),
      (1 - (u : ℝ)) • h (ρ • circleVector w) + ((u : ℝ) * ρ) • L (circleVector w) ≠ 0 :=
        fun u w e => by
    set x := ρ • circleVector w
    have hx : ‖x‖ = ρ := by simp [x, norm_smul, norm_circleVector, abs_of_pos hρ]
    have hLx : L x = -((1 - (u : ℝ)) • (h x - L x)) := by
      rw [eq_neg_iff_add_eq_zero, ← e, mul_smul, ← map_smul L ρ]
      module
    have h1 := (hbound x).trans_eq ((congrArg norm hLx).trans (norm_neg _))
    rw [norm_smul (1 - (u : ℝ)) (h x - L x), Real.norm_of_nonneg (by linarith [u.2.2]), hx] at h1
    have h2 : ‖h x - L x‖ ≤ c / 2 * ρ := hx ▸ (hball (hsub (hmem w))).1
    nlinarith [u.2.1, norm_nonneg (h x - L x), mul_pos hc0 hρ]
  have hcont : Continuous fun w : Circle => h (ρ • circleVector w) :=
    hc.comp_continuous (continuous_circleVector.const_smul ρ) fun w =>
      (hball (hsub (hmem w))).2
  have hf0 : ∀ w, h (ρ • circleVector w) ≠ 0 := fun w e => hne 0 w (by simpa using e)
  refine ⟨ρ, hρ, min_le_right _ _, hsub.trans fun x hx => (hball hx).2,
    ⟨fun w => ⟨_, hf0 w⟩, hcont.subtype_mk _⟩, fun w => rfl, ?_⟩
  refine .trans (g := (linearSphereClass L).comp circleSphere) ?_
    (((linearSphereClass_homotopic_iff L).2 hA).comp (.refl _))
  refine .trans (g := ⟨fun w => ⟨ρ • L (circleVector w), smul_ne_zero hρ.ne' fun e =>
    circleVector_ne_zero w (L.map_eq_zero_iff.1 e)⟩,
      (L.continuous.comp continuous_circleVector).const_smul ρ |>.subtype_mk _⟩) ⟨?_⟩ ⟨?_⟩
  · exact
      { toFun := fun z => ⟨_, hne z.1 z.2⟩
        continuous_toFun := (((continuous_const.sub
            (continuous_subtype_val.comp continuous_fst)).smul (hcont.comp continuous_snd)).add
          (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
            ((L.continuous.comp continuous_circleVector).comp continuous_snd))).subtype_mk _
        map_zero_left := fun w => Subtype.ext (by simp)
        map_one_left := fun w => Subtype.ext (by simp) }
  · exact
      { toFun := fun z => ⟨((1 - (z.1 : ℝ)) * ρ + z.1) • L (circleVector z.2), smul_ne_zero
          (ne_of_gt (by
            rcases z.1.2.1.eq_or_lt with e | e
            · rw [← e]; simpa using hρ
            · nlinarith [z.1.2.2]))
          fun e => circleVector_ne_zero z.2 (L.map_eq_zero_iff.1 e)⟩
        continuous_toFun := ((((continuous_const.sub
            (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
              (continuous_subtype_val.comp continuous_fst)).smul
            ((L.continuous.comp continuous_circleVector).comp continuous_snd)).subtype_mk _
        map_zero_left := fun w => Subtype.ext (by simp)
        map_one_left := fun w => Subtype.ext (by simp [linearSphereClass, circleSphere]) }

/-- Anticlockwise meridians of one point are homologous. -/
theorem IsPointMeridian.loopHomologyClass_eq {S : ClosedOrientedManifold 2} {P : Set S.carrier}
    {p : S.carrier} {γ γ' : C(Circle, ↥Pᶜ)} (h : IsPointMeridian S P p γ)
    (h' : IsPointMeridian S P p γ') : loopHomologyClass γ = loopHomologyClass γ' := by
  obtain ⟨φ, hl, hi, ho, hP, hp, hγ⟩ := h
  obtain ⟨ψ, hl', hi', ho', hP', hp', hγ'⟩ := h'
  obtain ⟨Φ, hΦ0, hΦ⟩ := hl' 0
  have hq : φ 0 = ψ 0 := hp.trans hp'.symm
  have hΦp : φ 0 ∈ Φ.target := by rw [hq, hΦ hΦ0]; exact Φ.map_source hΦ0
  have hcφ : Continuous φ :=
    continuous_iff_continuousAt.2 fun x => (hl x).contMDiffAt.continuousAt
  set h : E2 → E2 := Φ.symm ∘ φ with hdef
  set V := φ ⁻¹' Φ.target
  have hVo : IsOpen V := Φ.open_target.preimage hcφ
  have hback : ∀ x ∈ V, ψ (h x) = φ x := fun x hx =>
    (hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)
  have h0 : h 0 = 0 := hi' ((hback 0 hΦp).trans hq)
  have hdiff : MDifferentiableAt (𝓡 2) (𝓡 2) h 0 :=
    ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hΦp)).mdifferentiableAt
      (by simp)).comp 0 ((hl 0).mdifferentiableAt (by simp))
  have hψd : MDifferentiableAt (𝓡 2) (𝓡 2) ψ (h 0) :=
    (hl' _).mdifferentiableAt (by simp)
  have hor : PreservesOrientationAt (standardOrientation 2) (standardOrientation 2) h 0 := by
    refine PreservesOrientationAt.of_comp_left (g := ψ) (ho' (h 0)) ?_ hψd hdiff
    exact PreservesOrientationAt.congr (ho 0)
      ((Filter.eventually_of_mem (hVo.mem_nhds hΦp) hback).mono fun x hx => hx)
  have hdet : 0 < (fderiv ℝ h 0).det := by
    have := hor
    rw [PreservesOrientationAt, differential, mfderiv_eq_fderiv] at this
    exact (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 2)).1 this
  have hcont : ContinuousOn h V :=
    Φ.contMDiffOn_invFun.continuousOn.comp hcφ.continuousOn fun _ hx => hx
  obtain ⟨ρ, hρ, hρ1, hρV, f, hf, hhom⟩ := exists_homotopic_circle hdet h0
    (mdifferentiableAt_iff_differentiableAt.1 hdiff).hasFDerivAt (hVo.mem_nhds hΦp) hcont
  let g : C({v : E2 // v ≠ 0}, ↥Pᶜ) :=
    ⟨fun v => ⟨ψ v, fun hv => v.2 ((hP' _).1 hv)⟩,
      ((continuous_iff_continuousAt.2 fun x => (hl' x).contMDiffAt.continuousAt).comp
        continuous_subtype_val).subtype_mk _⟩
  have hsmall : γ.Homotopic (g.comp f) := ⟨{
    toFun := fun z => ⟨φ (((1 - (z.1 : ℝ)) + z.1 * ρ) • circleVector z.2), fun hz => by
      refine smul_ne_zero (ne_of_gt ?_) (circleVector_ne_zero z.2) ((hP _).1 hz)
      rcases z.1.2.1.eq_or_lt with e | e
      · rw [← e]; simp
      · nlinarith [z.1.2.2, mul_pos e hρ]⟩
    continuous_toFun := (hcφ.comp (((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
      (continuous_circleVector.comp continuous_snd))).subtype_mk _
    map_zero_left := fun w => Subtype.ext (by simp [hγ, circleVector])
    map_one_left := fun w => Subtype.ext (by
      show φ _ = ψ (f w)
      rw [hf, hback _ (hρV (by simp [norm_smul, norm_circleVector, abs_of_pos hρ]))]
      simp) }⟩
  have hlast : g.comp ((sphereToPunctured 2).comp circleSphere) = γ' :=
    ContinuousMap.ext fun w => Subtype.ext (by rw [hγ']; rfl)
  rw [loopHomologyClass_eq_map γ, loopHomologyClass_eq_map γ',
    Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic
      (hsmall.trans (((ContinuousMap.Homotopic.refl g).comp hhom).trans (by rw [hlast])))]

end Canon

end
