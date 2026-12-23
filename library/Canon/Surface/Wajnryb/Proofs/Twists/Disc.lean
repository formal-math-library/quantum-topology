/-
Homeomorphisms supported in a disc are isotopic to the identity.
-/
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Topology.IsotopyClasses
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Homeomorphisms supported in a disc

A homeomorphism of a compact Hausdorff space that is the identity outside a ball of a chart is
isotopic to the identity: Alexander's isotopy in the closed ball, extended by the identity.

## Main results

* `Homeomorph.isotopicThrough_one_of_support_ball`
-/

open Set Function Metric Topology

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A homeomorphism that fixes every point outside a ball whose closure lies in a chart is
isotopic to the identity. -/
theorem isotopicThrough_one_of_support_ball (f : X ≃ₜ X) (e : OpenPartialHomeomorph X E) {r : ℝ}
    (hr : 0 < r) (hball : closedBall 0 r ⊆ e.target)
    (hf : ∀ x ∉ e.symm '' ball 0 r, f x = x) : IsotopicThrough ⊤ f 1 := by
  set D : Set X := e.symm '' closedBall 0 r with hD
  have hDc : IsClosed D :=
    ((isCompact_closedBall 0 r).image_of_continuousOn (e.continuousOn_symm.mono hball)).isClosed
  -- the homeomorphism keeps the disc
  have hfD : ∀ x ∈ D, f x ∈ D := fun x hx => by
    by_contra h
    have h' := f.injective (hf (f x) fun h' => h (image_mono ball_subset_closedBall h'))
    exact h (h'.symm ▸ hx)
  have hfD' : ∀ x ∈ D, f.symm x ∈ D := fun x hx => by
    by_contra h
    have h' := hf (f.symm x) fun h' => h (image_mono ball_subset_closedBall h')
    rw [f.apply_symm_apply] at h'
    exact h (h' ▸ hx)
  have hmem : ∀ y : closedBall (0 : E) 1, r • (y : E) ∈ closedBall (0 : E) r := fun y => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 y.2)
  have hnorm : ∀ x ∈ D, ‖r⁻¹ • e x‖ ≤ 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [e.right_inv (hball hz), norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_le_iff₀ hr, mul_one]
    exact mem_closedBall_zero_iff.1 hz
  have hsrc : ∀ x ∈ D, x ∈ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hball hz)
  -- the disc as the unit ball
  let ψ : closedBall (0 : E) 1 ≃ₜ D :=
    { toFun := fun y => ⟨e.symm (r • (y : E)), _, hmem y, rfl⟩
      invFun := fun x => ⟨r⁻¹ • e x.1, mem_closedBall_zero_iff.2 (hnorm x.1 x.2)⟩
      left_inv := fun y => Subtype.ext (by
        simp [e.right_inv (hball (hmem y)), hr.ne'])
      right_inv := fun x => Subtype.ext (by simp [hr.ne', e.left_inv (hsrc x.1 x.2)])
      continuous_toFun := (e.continuousOn_symm.comp_continuous (by fun_prop)
        fun y => hball (hmem y)).subtype_mk _
      continuous_invFun := ((e.continuousOn.comp_continuous continuous_subtype_val
        fun x => hsrc x.1 x.2).const_smul r⁻¹).subtype_mk _ }
  let fD : D ≃ₜ D :=
    { toFun := fun x => ⟨f x.1, hfD x.1 x.2⟩
      invFun := fun x => ⟨f.symm x.1, hfD' x.1 x.2⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (f.apply_symm_apply _)
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  -- a point of the disc on the boundary circle lies outside the open ball
  have hedge : ∀ z : E, ‖z‖ = r → e.symm z ∉ e.symm '' ball 0 r := fun z hz ⟨w, hw, hwz⟩ => by
    have hzw := e.symm.injOn (hball (ball_subset_closedBall hw))
      (hball (mem_closedBall_zero_iff.2 hz.le)) hwz
    rw [hzw, mem_ball_zero_iff, hz] at hw
    exact lt_irrefl r hw
  obtain ⟨F, hF0, hF1, hFh, hFs⟩ :=
    exists_isotopy_of_forall_norm_eq_one (ψ.trans (fD.trans ψ.symm)) fun y hy => by
      show ψ.symm (fD (ψ y)) = y
      rw [ψ.symm_apply_eq]
      refine Subtype.ext (hf _ (hedge _ ?_))
      rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hr.le]
  classical
  let K : unitInterval × X → X := fun p =>
    if h : p.2 ∈ D then ((ψ (F (p.1, ψ.symm ⟨p.2, h⟩))) : X) else p.2
  have hKin : ∀ t x (h : x ∈ D), K (t, x) = ψ (F (t, ψ.symm ⟨x, h⟩)) := fun t x h => dif_pos h
  have hKout : ∀ t x, x ∉ e.symm '' ball 0 r → K (t, x) = x := fun t x hx => by
    by_cases h : x ∈ D
    · obtain ⟨z, hz, rfl⟩ := id h
      have hzr : ‖z‖ = r := le_antisymm (mem_closedBall_zero_iff.1 hz)
        (not_lt.1 fun hlt => hx ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩)
      rw [hKin t _ h, hFs t _ ?_, ψ.apply_symm_apply]
      show ‖r⁻¹ • e (e.symm z)‖ = 1
      rw [e.right_inv (hball hz), norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hzr,
        inv_mul_cancel₀ hr.ne']
    · exact dif_neg h
  have hopen : IsOpen (e.symm '' ball 0 r) :=
    e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hball)
  have hKc : Continuous K := by
    have h1 : ContinuousOn K (univ ×ˢ D) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (ψ.continuous.comp (F.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk (ψ.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)))))).congr
        fun p => (hKin p.1.1 p.1.2 p.2.2).symm
    have h2 : ContinuousOn K (univ ×ˢ (e.symm '' ball 0 r)ᶜ) :=
      continuousOn_snd.congr fun p hp => hKout p.1 p.2 hp.2
    refine continuousOn_univ.1 ?_
    rw [show (univ : Set (unitInterval × X)) = univ ×ˢ D ∪ univ ×ˢ (e.symm '' ball 0 r)ᶜ by
      refine (eq_univ_iff_forall.2 fun p => ?_).symm
      by_cases h : p.2 ∈ e.symm '' ball 0 r
      · exact Or.inl ⟨trivial, image_mono ball_subset_closedBall h⟩
      · exact Or.inr ⟨trivial, h⟩]
    exact h1.union_of_isClosed h2 (isClosed_univ.prod hDc)
      (isClosed_univ.prod hopen.isClosed_compl)
  have hKbij : ∀ t, Bijective fun x => K (t, x) := fun t => by
    have hD' : ∀ x, x ∉ D → K (t, x) = x := fun x hx => dif_neg hx
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · dsimp only at hxy
      by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
      · rw [hKin t x hx, hKin t y hy] at hxy
        exact congrArg Subtype.val (ψ.symm.injective ((hFh t).injective
          (ψ.injective (Subtype.ext hxy))))
      · rw [hKin t x hx, hD' y hy] at hxy
        exact absurd (hxy ▸ (ψ _).2) hy
      · rw [hD' x hx, hKin t y hy] at hxy
        exact absurd (hxy ▸ (ψ _).2) hx
      · rwa [hD' x hx, hD' y hy] at hxy
    · by_cases hy : y ∈ D
      · obtain ⟨z, hz⟩ := (hFh t).surjective (ψ.symm ⟨y, hy⟩)
        dsimp only at hz
        refine ⟨(ψ z : X), ?_⟩
        show K (t, (ψ z : X)) = y
        rw [hKin t _ (ψ z).2, Subtype.coe_eta, ψ.symm_apply_apply, hz, ψ.apply_symm_apply]
      · exact ⟨y, hD' y hy⟩
  refine (isotopicThrough_iff.2 ⟨⟨K, hKc⟩, fun x => ?_, fun x => ?_, fun t =>
    ⟨(show Continuous (Equiv.ofBijective _ (hKbij t)) from
      hKc.comp (Continuous.prodMk_right t)).homeoOfEquivCompactToT2, Subgroup.mem_top _,
      fun x => rfl⟩⟩).symm
  · by_cases h : x ∈ D
    · show K (0, x) = x
      rw [hKin 0 x h, hF0, ψ.apply_symm_apply]
    · exact dif_neg h
  · by_cases h : x ∈ D
    · show K (1, x) = f x
      rw [hKin 1 x h, hF1]
      show ((ψ (ψ.symm (fD (ψ (ψ.symm ⟨x, h⟩))))) : X) = f x
      rw [ψ.apply_symm_apply, ψ.apply_symm_apply]
      rfl
    · exact (dif_neg h).trans (hf x fun h' => h (image_mono ball_subset_closedBall h')).symm

end Homeomorph
