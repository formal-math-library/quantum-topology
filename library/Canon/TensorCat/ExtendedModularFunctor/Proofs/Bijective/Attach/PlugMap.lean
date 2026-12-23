/-
The map which puts a band in the place of a circle.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.BandUnion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.PlaneCharts
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.PlaneMove

/-!
# A band in the place of a circle

On a surface together with the band, squeeze the surface along a plane about the circle `i` and
put the band, in its coordinate, between the radii `1` and `16`, possibly after an exchange of its
holes.  This identifies exactly the circle `i` and the hole which goes to the radius `16`, and
carries the other hole to the circle `i`.

## Main definitions

* `BordismPresentation.ModularFunctor.plugMap hD e`: the map.

## Main results

* `BordismPresentation.ModularFunctor.image_plugMap`, `plugMap_eq_iff`.
* `BordismPresentation.ModularFunctor.preserves_plugMap`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface BordismB.StereoSphere Metric Set Function Filter
open Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S : ParametrizedSurface}

theorem openBody_subset_body (S : ParametrizedSurface) : S.openBody ⊆ S.body :=
  compl_subset_compl.2 (iUnion_mono fun _ => image_mono ball_subset_closedBall)

/-- The coordinate of the band is continuous at its finite points. -/
theorem continuousAt_pairCoord (z : ℂ) : ContinuousAt pairCoord (pairPoint z) := by
  refine isOpenEmbedding_pairPoint.continuousAt_iff.1 ?_
  exact continuousAt_id.congr (Eventually.of_forall fun w => (pairCoord_pairPoint w).symm)

variable (i : S.index) {D : ℂ → S.surface.carrier} (hD : IsOpenEmbedding D)
  (e : S2 ≃ₜ S2)

/-- The squeeze on the surface and the band in its place in the plane `D`. -/
def plugMap : (bandUnion S).surface.carrier → S.surface.carrier :=
  Sum.elim (squeezeHomeo hD) (D ∘ pairCoord ∘ e)

theorem plugMap_inl (x : S.surface.carrier) : plugMap hD e (.inl x) = squeezeHomeo hD x :=
  rfl

theorem plugMap_inr (p : S2) : plugMap hD e (.inr p) = D (pairCoord (e p)) :=
  rfl

/-- The value at a point of the band with the coordinate `z`. -/
theorem plugMap_inr_of_eq {p : S2} {z : ℂ} (h : pairPoint z = e p) :
    plugMap hD e (.inr p) = D z := by
  rw [plugMap_inr, ← h, pairCoord_pairPoint]

variable {i} {σ : Fin 2 ≃ Fin 2} {e}
  (he : IsDiscHomeo (S := pairSphere) (T := pairSphere) σ e)

include he in
/-- A point of the band is in the coordinate between the radii `1` and `16`. -/
theorem exists_pairPoint_eq {p : S2} (hp : p ∈ pairSphere.body) :
    ∃ z, ‖z‖ ∈ Icc (1 : ℝ) 16 ∧ pairPoint z = e p :=
  mem_body_pairSphere.1 ((image_body_of_isDiscHomeo he).subset (mem_image_of_mem _ hp))

include he in
/-- The hole which goes to the radius `16`. -/
theorem apply_disc_glued {v : ℂ} (hv : v ∈ closedBall (0 : ℂ) 1) :
    e (pairSphere.disc (σ.symm 0) v) = pairFlip (pairPoint v) := by
  refine (he.2 (σ.symm 0) v hv).trans ?_
  rw [σ.apply_symm_apply]
  rfl

include he in
/-- The hole which goes to the circle. -/
theorem apply_disc_kept {v : ℂ} (hv : v ∈ closedBall (0 : ℂ) 1) :
    e (pairSphere.disc (σ.symm 1) v) = pairPoint v := by
  refine (he.2 (σ.symm 1) v hv).trans ?_
  rw [σ.apply_symm_apply]
  rfl

include he in
theorem continuousOn_plugMap : ContinuousOn (plugMap hD e) (bandUnion S).body := by
  rintro (x | p) hx
  · refine ContinuousAt.continuousWithinAt ?_
    exact (IsOpenEmbedding.inl.continuousAt_iff (g := plugMap hD e)).1
      (squeezeHomeo hD).continuous.continuousAt
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨z, -, hz⟩ := exists_pairPoint_eq he (inr_mem_body_surfaceSum.1 hx)
    exact (IsOpenEmbedding.inr.continuousAt_iff (g := plugMap hD e)).1
      (hD.continuous.continuousAt.comp ((hz ▸ continuousAt_pairCoord z).comp
        e.continuous.continuousAt))

variable (hDi : EqOn D (S.disc i) (closedBall 0 1))
  (hbody : ∀ z, 1 ≤ ‖z‖ → D z ∈ S.body)

/-- The radius of a squeezed point outside the unit disc. -/
theorem sixteen_le_norm_squeeze {w : ℂ} (hw : 1 ≤ ‖w‖) :
    16 ≤ ‖squeezeFactor ‖w‖ • w‖ := by
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (one_le_squeezeFactor _)), mul_comm]
  have := strictMonoOn_mul_squeezeFactor.monotoneOn (mem_Ici.2 zero_le_one)
    (mem_Ici.2 (norm_nonneg w)) hw
  simpa [squeezeFactor_of_le_one le_rfl] using this

/-- A squeezed point is at the radius `16` only from the unit circle. -/
theorem norm_eq_one_of_squeeze {w : ℂ} (h : ‖squeezeFactor ‖w‖ • w‖ = 16) : ‖w‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (one_le_squeezeFactor _)), mul_comm] at h
  refine strictMonoOn_mul_squeezeFactor.injOn (norm_nonneg w) (mem_Ici.2 zero_le_one) ?_
  simpa [squeezeFactor_of_le_one le_rfl] using h

include hDi in
/-- A point of the surface in the plane lies outside the open unit disc. -/
theorem one_le_norm_of_mem_body {w : ℂ} (h : D w ∈ S.body) : 1 ≤ ‖w‖ :=
  not_lt.1 fun hlt => h (mem_iUnion.2
    ⟨i, w, mem_ball_zero_iff.2 hlt, (hDi (mem_closedBall_zero_iff.2 hlt.le)).symm⟩)

include he hDi hbody in
/-- **The map takes the surface with the band onto the surface.** -/
theorem image_plugMap : plugMap hD e '' (bandUnion S).body = S.body := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x | p, hx, rfl⟩
    · rw [plugMap_inl]
      have hx' := inl_mem_body_surfaceSum.1 hx
      by_cases hr : x ∈ range D
      · obtain ⟨w, rfl⟩ := hr
        rw [squeezeHomeo_apply]
        exact hbody _ (le_trans (by norm_num) (sixteen_le_norm_squeeze
          (one_le_norm_of_mem_body hDi hx')))
      · rwa [squeezeHomeo_of_notMem hD hr]
    · obtain ⟨z, hz, hpz⟩ := exists_pairPoint_eq he (inr_mem_body_surfaceSum.1 hx)
      exact (plugMap_inr_of_eq hD e hpz).symm ▸ hbody z hz.1
  · by_cases hr : x ∈ range D
    · obtain ⟨z, rfl⟩ := hr
      by_cases hz : ‖z‖ ≤ 16
      · refine ⟨Sum.inr (e.symm (pairPoint z)), inr_mem_body_surfaceSum.2 ?_,
          (congrArg D ((congrArg pairCoord (e.apply_symm_apply _)).trans
            (pairCoord_pairPoint z)))⟩
        have h := image_body_of_isDiscHomeo he
        obtain ⟨p, hp, hpe⟩ := h.symm.subset (mem_body_pairSphere.2
          ⟨z, ⟨one_le_norm_of_mem_body hDi hx, hz⟩, rfl⟩)
        exact (show e.symm (pairPoint z) = p from
          e.injective ((e.apply_symm_apply _).trans hpe.symm)) ▸ hp
      · obtain ⟨y, hy⟩ := (squeezeHomeo hD).surjective (D z)
        obtain ⟨w, rfl⟩ : y ∈ range D := by
          by_contra h
          rw [squeezeHomeo_of_notMem hD h] at hy
          exact h (hy ▸ mem_range_self z)
        refine ⟨Sum.inl (D w), inl_mem_body_surfaceSum.2 (hbody w (not_lt.1 fun hlt => hz ?_)), hy⟩
        rw [squeezeHomeo_apply] at hy
        rw [← hD.injective hy, norm_smul, squeezeFactor_of_le_one hlt.le, Real.norm_of_nonneg
          (by norm_num)]
        linarith
    · exact ⟨Sum.inl x, inl_mem_body_surfaceSum.2 hx, squeezeHomeo_of_notMem hD hr⟩

include he hDi in
/-- A point of the surface and one of the band have one image only as seam partners. -/
theorem seam_of_plugMap_eq {x : S.surface.carrier} {p : S2}
    (hx : (Sum.inl x : (bandUnion S).surface.carrier) ∈ (bandUnion S).body)
    (hp : (Sum.inr p : (bandUnion S).surface.carrier) ∈ (bandUnion S).body)
    (h : plugMap hD e (.inl x) = plugMap hD e (.inr p)) :
    (bandUnion S).Seam (.inl i) (.inr (σ.symm 0)) (.inl x) (.inr p) := by
  obtain ⟨z, hz, hpz⟩ := exists_pairPoint_eq he (inr_mem_body_surfaceSum.1 hp)
  rw [plugMap_inl, plugMap_inr, ← hpz, pairCoord_pairPoint] at h
  obtain ⟨w, rfl⟩ : x ∈ range D := by
    by_contra hx'
    rw [squeezeHomeo_of_notMem hD hx'] at h
    exact hx' ⟨z, h.symm⟩
  rw [squeezeHomeo_apply] at h
  have h' := hD.injective h
  have hw : 1 ≤ ‖w‖ := one_le_norm_of_mem_body hDi (inl_mem_body_surfaceSum.1 hx)
  have hn : ‖w‖ = 1 :=
    norm_eq_one_of_squeeze (le_antisymm (h' ▸ hz.2) (sixteen_le_norm_squeeze hw))
  refine ⟨w, mem_sphere_zero_iff_norm.2 hn,
    congrArg Sum.inl (hDi (mem_closedBall_zero_iff.2 hn.le)), congrArg Sum.inr (e.injective ?_)⟩
  have hv : -starRingEnd ℂ w ∈ closedBall (0 : ℂ) 1 := by simp [hn]
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hn ▸ one_pos)
  rw [apply_disc_glued he hv, pairFlip_pairPoint (by simpa using hw0), ← hpz]
  congr 1
  rw [← h', hn, squeezeFactor_of_le_one le_rfl, Complex.real_smul,
    ← Complex.inv_eq_conj hn]
  field_simp
  norm_num

include he hDi in
/-- **The map identifies exactly the seam partners.** -/
theorem plugMap_eq_iff {x y : (bandUnion S).surface.carrier} (hx : x ∈ (bandUnion S).body)
    (hy : y ∈ (bandUnion S).body) :
    plugMap hD e x = plugMap hD e y ↔ x = y ∨
      (bandUnion S).Seam (.inl i) (.inr (σ.symm 0)) x y ∨
        (bandUnion S).Seam (.inl i) (.inr (σ.symm 0)) y x := by
  constructor
  · intro h
    rcases x with x | p <;> rcases y with y | q
    · exact Or.inl (congrArg Sum.inl ((squeezeHomeo hD).injective h))
    · exact Or.inr (Or.inl (seam_of_plugMap_eq hD he hDi hx hy h))
    · exact Or.inr (Or.inr (seam_of_plugMap_eq hD he hDi hy hx h.symm))
    · obtain ⟨z, -, hz⟩ := exists_pairPoint_eq he (inr_mem_body_surfaceSum.1 hx)
      obtain ⟨w, -, hw⟩ := exists_pairPoint_eq he (inr_mem_body_surfaceSum.1 hy)
      have h' : z = w := hD.injective
        ((plugMap_inr_of_eq hD e hz).symm.trans (h.trans (plugMap_inr_of_eq hD e hw)))
      exact Or.inl (congrArg Sum.inr
        (e.injective (hz.symm.trans ((congrArg pairPoint h').trans hw))))
  · have hseam : ∀ w ∈ sphere (0 : ℂ) 1, plugMap hD e (.inl (S.disc i w)) =
        plugMap hD e (.inr (pairSphere.disc (σ.symm 0) (-starRingEnd ℂ w))) := fun w hw => by
      have hn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 (hn ▸ one_pos)
      rw [plugMap_inl, plugMap_inr, apply_disc_glued he (by simp [hn]),
        pairFlip_pairPoint (by simpa using hw0), pairCoord_pairPoint,
        ← hDi (sphere_subset_closedBall hw), squeezeHomeo_apply, hn,
        squeezeFactor_of_le_one le_rfl, Complex.real_smul, ← Complex.inv_eq_conj hn]
      congr 1
      field_simp
      norm_num
    rintro (rfl | ⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩)
    exacts [rfl, hseam w hw, (hseam w hw).symm]

include hDi hD in
/-- The plane preserves orientation everywhere. -/
theorem preservesOrientationAt_plane (z : ℂ) :
    Surface.PreservesOrientationAt S.surface.orientation D z := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  refine preservesOrientationAt_of_isPreconnected hE isOpen_univ hD.continuous.continuousOn
    hD.injective.injOn isPreconnected_univ (subset_univ _) (mem_univ (0 : ℂ)) ?_ (mem_univ z)
  refine (S.preserves_disc i 0 (mem_ball_self one_pos)).congr ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
  exact (hDi (ball_subset_closedBall hw)).symm

include he hDi in
/-- **The map preserves orientation inside.** -/
theorem preserves_plugMap (φ : ℂ → (bandUnion S).surface.carrier) (z : ℂ)
    (hz : φ z ∈ (bandUnion S).openBody) (hc : ContinuousAt φ z)
    (h : Surface.PreservesOrientationAt (bandUnion S).surface.orientation φ z) :
    Surface.PreservesOrientationAt S.surface.orientation (plugMap hD e ∘ φ) z := by
  have hb := openBody_subset_body _ hz
  cases hz' : φ z with
  | inl x =>
    obtain ⟨ψ, hψ, hψc, hψo⟩ := preservesOrientationAt_of_inl hc h hz'
    refine (hψo.comp_homeomorph hψc (preserves_squeezeHomeo hD)).congr ?_
    exact hψ.mono fun w hw => (congrArg (plugMap hD e) hw).symm
  | inr p =>
    obtain ⟨ψ, hψ, hψc, hψo⟩ := preservesOrientationAt_of_inr hc h hz'
    obtain ⟨ζ, -, hζ⟩ := exists_pairPoint_eq he (p := p)
      (inr_mem_body_surfaceSum.1 (hz' ▸ hb))
    have hψz : ψ z = p := (Sum.inr_injective (hz'.symm.trans hψ.eq_of_nhds)).symm
    let g : ℂ → ℂ := fun w => pairCoord (e (ψ w))
    have heψ : ContinuousAt (fun w => e (ψ w)) z := e.continuous.continuousAt.comp hψc
    have hg : ContinuousAt g z :=
      ContinuousAt.comp (g := pairCoord) (f := fun w => e (ψ w))
        (by simp only [hψz, ← hζ]; exact continuousAt_pairCoord ζ) heψ
    have hev : (fun w => e (ψ w)) =ᶠ[𝓝 z] pairPoint ∘ g := by
      filter_upwards [heψ.preimage_mem_nhds (isOpenEmbedding_pairPoint.isOpen_range.mem_nhds
        ⟨ζ, by simp only [hψz, hζ]⟩)] with w ⟨u, hu⟩
      have hu' : pairPoint u = e (ψ w) := hu
      show e (ψ w) = pairPoint (pairCoord (e (ψ w)))
      rw [← hu', pairCoord_pairPoint]
    refine (preservesOrientationAt_change_plane
      (o := pairSphere.surface.orientation) (p := pairPoint) isOpenEmbedding_pairPoint
      preservesOrientationAt_pairPoint hg ((hψo.comp_homeomorph hψc he.1).congr hev)
      (preservesOrientationAt_plane hD hDi _)).congr ?_
    exact hψ.mono fun w hw => (congrArg (plugMap hD e) hw).symm

end BordismPresentation.ModularFunctor

end
