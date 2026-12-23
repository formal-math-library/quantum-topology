/-
A slab of space in the 3-sphere straightened.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.DGGPR.Proofs.Spanning.Neck.CouponBall

/-!
# A slab in the 3-sphere straightened

A positive embedding of the slab `0 < z < 1` of space into the 3-sphere is, near a compact subset
of the slab, the inverse stereographic projection followed by a diffeomorphism.

## Main results

* `BordismPresentation.ModularFunctor.exists_diffeomorph_eq_stereo`.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set Metric Filter DGGPR.Spanning
open Knot (coords3)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The map of space onto the slab `0 < z < 1`. -/
def slabMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + p.1, 1 / 2 + p.2.1, 1 / 2 + Real.arctan p.2.2 / Real.pi)

theorem contDiff_slabMap : ContDiff ℝ ∞ slabMap :=
  (contDiff_const.add contDiff_fst).prodMk ((contDiff_const.add contDiff_snd.fst).prodMk
    (contDiff_const.add ((Real.contDiff_arctan.comp contDiff_snd.snd).div_const _)))

theorem injective_slabMap : Function.Injective slabMap := fun p q h => by
  simp only [slabMap, Prod.mk.injEq, add_right_inj,
    div_left_inj' Real.pi_pos.ne'] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Real.arctan_injective h.2.2))

theorem slabMap_mem_coneSlab (p : ℝ × ℝ × ℝ) : slabMap p ∈ coneSlab := by
  have h1 := Real.arctan_lt_pi_div_two p.2.2
  have h2 := Real.neg_pi_div_two_lt_arctan p.2.2
  have hl : -(1 / 2 : ℝ) < Real.arctan p.2.2 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith
  have hu : Real.arctan p.2.2 / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  exact ⟨show (0 : ℝ) < 1 / 2 + _ by linarith, show (1 / 2 : ℝ) + _ < 1 by linarith⟩

theorem det3_fderiv_slabMap (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ slabMap p (1, 0, 0)) (fderiv ℝ slabMap p (0, 1, 0))
      (fderiv ℝ slabMap p (0, 0, 1)) := by
  have hz : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ))
  have hy : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p (hasFDerivAt_snd (𝕜 := ℝ))
  have h : HasFDerivAt slabMap _ p := (hasFDerivAt_fst.const_add (1 / 2)).prodMk
    ((hy.const_add (1 / 2)).prodMk
      (((((Real.hasDerivAt_arctan p.2.2).comp_hasFDerivAt p hz).mul_const
      Real.pi⁻¹).const_add (1 / 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [div_eq_mul_inv])))
  rw [h.fderiv]
  simp [det3]
  positivity

/-- A compact part of the slab comes from a bounded part of space. -/
theorem exists_slabMap_eq {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hs : K ⊆ coneSlab) :
    ∃ R > (0 : ℝ), ∀ p ∈ K, ∃ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      slabMap (coords3 (R • v)) = p := by
  set g : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    Skein.ofCoords3 (p.1 - 1 / 2, p.2.1 - 1 / 2, Real.tan ((p.2.2 - 1 / 2) * Real.pi))
  have hI : ∀ p ∈ coneSlab,
      (p.2.2 - 1 / 2) * Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun p hp =>
    ⟨by nlinarith [Real.pi_pos, hp.1], by nlinarith [Real.pi_pos, hp.2]⟩
  have hg : ContinuousOn g K := by
    refine Skein.ofCoords3.continuous.comp_continuousOn ((by fun_prop : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => p.1 - 1 / 2) K).prodMk ((by fun_prop : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => p.2.1 - 1 / 2) K).prodMk ?_))
    exact Real.continuousOn_tan_Ioo.comp (by fun_prop) fun p hp => hI p (hs hp)
  obtain ⟨R, hR, hb⟩ := (hK.image_of_continuousOn hg).isBounded.subset_ball_lt 0 0
  refine ⟨R, hR, fun p hp => ⟨R⁻¹ • g p, ?_, ?_⟩⟩
  · have := mem_ball_zero_iff.1 (hb (mem_image_of_mem g hp))
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
      inv_mul_lt_iff₀ hR]
    linarith
  · rw [smul_inv_smul₀ hR.ne', Skein.coords3_ofCoords3]
    simp only [slabMap, Real.arctan_tan (hI p (hs hp)).1 (hI p (hs hp)).2]
    field_simp [Real.pi_pos.ne']
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- **A slab straightened.**  Near a compact part of the slab a positive embedding of the slab
into the 3-sphere is a diffeomorphism after the inverse stereographic projection. -/
theorem exists_diffeomorph_eq_stereo
    {χ : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt (Manifold.sphereOrientation 3) χ p)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hs : K ⊆ coneSlab) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
      ∀ p ∈ K, g ∘ χ =ᶠ[𝓝 p] fun p => Knot.stereoInv !₂[p.1, p.2.1, p.2.2] := by
  have _hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨R, hR, hcov⟩ := exists_slabMap_eq hK hs
  set ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := fun v => slabMap (coords3 (R • v))
  have hψs : ContDiff ℝ ∞ ψ :=
    contDiff_slabMap.comp (coords3.contDiff.comp (contDiff_const_smul R))
  have hψi : Function.Injective ψ := fun v w h =>
    smul_right_injective _ hR.ne' (Knot.coords3_injective (injective_slabMap h))
  have hsm : ∀ v : EuclideanSpace ℝ (Fin 3), (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) (fun v => R • v) v := fun v => by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => R • v) v =
      R • ContinuousLinearMap.id ℝ _ from (R • ContinuousLinearMap.id ℝ _).fderiv]
    simp [ContinuousLinearMap.det, LinearMap.det_smul, pow_pos hR]
  have hψo : ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ψ v := fun v =>
    (preservesAt_space_of_det3_pos (det3_fderiv_slabMap _)).comp
      ((Manifold.Orientation.preserves_iff_forall_preservesAt.1 CGP.UnitBall.preserves_coords3
        (R • v)).comp (hsm v) coords3.differentiableAt.mdifferentiableAt
        (differentiableAt_id.const_smul R).mdifferentiableAt)
      (contDiff_slabMap.differentiable (by simp) _).mdifferentiableAt
      ((coords3.differentiable.comp (differentiable_id.const_smul R)) v).mdifferentiableAt
  have hψm : ∀ v, ψ v ∈ coneSlab := fun v => slabMap_mem_coneSlab _
  have key : ∀ (f : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ f coneSlab → InjOn f coneSlab →
      (∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt (Manifold.sphereOrientation 3) f p) →
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f ∘ ψ) ∧ Function.Injective (f ∘ ψ) ∧
        (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) (f ∘ ψ) := by
    intro f hf hfi hfo
    have ho : ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
        (f ∘ ψ) v := fun v => (hfo _ (hψm v)).comp (hψo v)
      ((hf.contMDiffAt (isOpen_coneSlab.mem_nhds (hψm v))).mdifferentiableAt (by simp))
      (hψs.differentiable (by simp) v).mdifferentiableAt
    refine ⟨fun v => ?_, fun v w h => hψi (hfi (hψm v) (hψm w) h),
      Manifold.Orientation.preserves_iff_forall_preservesAt.2 ho⟩
    obtain ⟨A, hA, -⟩ := ho v
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z =>
        (hf.contMDiffAt (isOpen_coneSlab.mem_nhds (hψm z))).comp z hψs.contMDiff.contMDiffAt) ?_
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) (f ∘ ψ) v) = A from funext fun u => (hA u).symm]
    exact A.bijective
  obtain ⟨hi, hii, hio⟩ := key χ hχ hinj hpos
  obtain ⟨hi', hii', hio'⟩ := key _ contMDiff_stereoInv_coords.contMDiffOn
    (by rw [stereoInv_coords_eq]; exact injective_stereoInv_ofCoords3.injOn)
    fun p _ => preserves_stereoInv_coords p
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨g, hgo, -, hg⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (Manifold.sphereOrientation 3) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) hi hii hio (fun _ => mem_univ _) hi' hii'
    hio' (fun _ => mem_univ _)
  refine ⟨g, hgo _, fun p hp => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hcov p hp
  have hψl : IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ψ := fun v => by
    obtain ⟨A, hA, -⟩ := hψo v
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun z => hψs.contMDiff.contMDiffAt) ?_
    rw [show ⇑(mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ψ v) = A from funext fun u => (hA u).symm]
    exact A.bijective
  have hmem : ψ '' ball 0 1 ∈ 𝓝 (ψ v) :=
    hψl.isOpenMap.image_mem_nhds (isOpen_ball.mem_nhds hv)
  filter_upwards [hmem] with q ⟨w, hw, hwq⟩
  rw [← hwq]
  exact hg w (ball_subset_closedBall hw)

end BordismPresentation.ModularFunctor

end
