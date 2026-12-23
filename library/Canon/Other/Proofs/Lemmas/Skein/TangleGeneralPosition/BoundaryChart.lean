import Canon.Other.Proofs.Lemmas.Analysis.RadialSqueeze
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Compression

/-!
# Positive half plane charts at boundary points

Every boundary point of an oriented surface is the centre of a positive half plane chart, which
can be taken inside any given neighbourhood of the point.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The reflection of the plane in the first axis. -/
def edgeFlip : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) -
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ))

@[simp] lemma edgeFlip_zero (v : EuclideanSpace ℝ (Fin 2)) : edgeFlip v 0 = v 0 := by
  simp [edgeFlip]

@[simp] lemma edgeFlip_one (v : EuclideanSpace ℝ (Fin 2)) : edgeFlip v 1 = -v 1 := by
  simp [edgeFlip]

lemma edgeFlip_edgeFlip (v : EuclideanSpace ℝ (Fin 2)) : edgeFlip (edgeFlip v) = v := by
  ext i
  fin_cases i <;> simp

lemma mapsTo_edgeFlip : MapsTo edgeFlip (range (𝓡∂ 2)) (range (𝓡∂ 2)) := fun v hv => by
  rw [range_modelWithCornersEuclideanHalfSpace] at hv ⊢
  simpa using hv

/-- The reflection of the half plane reverses its orientation. -/
lemma preservesOrientationAt_edgeFlip (p : EuclideanHalfSpace 2) :
    PreservesOrientationAt (ManifoldOrientation.halfSpace 2) (-ManifoldOrientation.halfSpace 2)
      (halfPlaneMap edgeFlip) p := by
  have hd : differential (𝓡∂ 2) (𝓡∂ 2) (halfPlaneMap edgeFlip) p = edgeFlip :=
    (mfderiv_halfPlaneMap edgeFlip.contDiff mapsTo_edgeFlip p).trans edgeFlip.fderiv
  have hbij : Bijective edgeFlip :=
    ⟨fun a b h => by simpa [edgeFlip_edgeFlip] using congrArg edgeFlip h,
      fun b => ⟨_, edgeFlip_edgeFlip b⟩⟩
  refine (preservesOrientationAt_or_neg (o' := ManifoldOrientation.halfSpace 2)
    (by rw [hd]; exact hbij)).resolve_left fun h => ?_
  obtain ⟨h', hiff⟩ := h
  have h1 := (hiff _).1 ((isPositiveFrame_pair
    (g := fun j => EuclideanSpace.single j (1 : ℝ)) rfl rfl).2 (by simp [SmoothDisc.cross]))
  change IsPositiveFrame _ (fun i => differential (𝓡∂ 2) (𝓡∂ 2) (halfPlaneMap edgeFlip) p
    (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ))) at h1
  simp only [hd] at h1
  have h2 := (isPositiveFrame_pair
    (g := fun j => edgeFlip (EuclideanSpace.single j (1 : ℝ))) rfl rfl).1 h1
  simp [SmoothDisc.cross] at h2
  linarith

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- An orientation preserving smooth open embedding of the half plane is a positive chart. -/
lemma isPositiveHalfPlaneChart_of_isOrientationPreserving {ψ : EuclideanHalfSpace 2 → F}
    (he : Topology.IsOpenEmbedding ψ) (hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (ho : IsOrientationPreserving (ManifoldOrientation.halfSpace 2) o ψ) :
    IsPositiveHalfPlaneChart o ψ := by
  refine ⟨he, hs, fun p => ?_⟩
  obtain ⟨h, hA⟩ := ho p
  exact (hA _).1 ((isPositiveFrame_pair
    (g := fun j => EuclideanSpace.single j (1 : ℝ)) rfl rfl).2 (by simp [SmoothDisc.cross]))

/-- Every boundary point is the centre of a positive half plane chart inside a given
neighbourhood. -/
theorem exists_isPositiveHalfPlaneChart {x : F} (hx : (𝓡∂ 2).IsBoundaryPoint x) {W : Set F}
    (hW : W ∈ 𝓝 x) :
    ∃ ψ, IsPositiveHalfPlaneChart o ψ ∧ ψ (halfPlanePoint 0) = x ∧ ∀ p, ψ p ∈ W := by
  set e := chartAt (EuclideanHalfSpace 2) x with he
  set a := extChartAt (𝓡∂ 2) x x with ha
  have ha0 : a 0 = 0 := extChartAt_zero_of_isBoundaryPoint hx
  have hN : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e x) := by
    refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x))) ?_
    refine (e.continuousAt_symm (e.map_source (mem_chart_source _ x))).preimage_mem_nhds ?_
    rwa [e.left_inv (mem_chart_source _ x)]
  rw [(𝓡∂ 2).isClosedEmbedding.isInducing.nhds_eq_comap] at hN
  obtain ⟨U, hU, hUN⟩ := Filter.mem_comap.1 hN
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  set δ := min ρ 1
  have hδ : 0 < δ := lt_min hρ one_pos
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => a + radialSqueeze δ (fun _ => (1 : ℝ)) 0 v with hf
  have hr : ContDiff ℝ ∞ (radialSqueeze δ (fun _ => (1 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2))) :=
    contDiff_radialSqueeze_one δ 0
  have hfs : ContDiff ℝ ∞ f := contDiff_const.add hr
  have hfinj : Injective f := fun v w h =>
    injective_radialSqueeze hδ hδ₁ isSqueezeWeight_one 0 (add_left_cancel h)
  have hf0 : ∀ v, 0 ≤ f v 0 ↔ 0 ≤ v 0 := fun v => by
    simp only [hf, PiLp.add_apply, ha0, zero_add]
    exact radialSqueeze_zero_nonneg_iff hδ isSqueezeWeight_one v
  have hfpos : ∀ v, 0 < SmoothDisc.cross (fderiv ℝ f v (EuclideanSpace.single 0 1))
      (fderiv ℝ f v (EuclideanSpace.single 1 1)) := fun v => by
    rw [show fderiv ℝ f v = fderiv ℝ (radialSqueeze δ (fun _ => (1 : ℝ))
      (0 : EuclideanSpace ℝ (Fin 2))) v from fderiv_const_add a]
    refine (isPositiveFrame_pair (g := fun j => fderiv ℝ (radialSqueeze δ (fun _ => (1 : ℝ))
      (0 : EuclideanSpace ℝ (Fin 2))) v (EuclideanSpace.single j (1 : ℝ))) rfl rfl).1 ?_
    exact isPositiveFrame_comp_of_inner_pos (L := LinearMap.id)
      (M := (fderiv ℝ (radialSqueeze δ (fun _ => (1 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 2))) v).toLinearMap)
      (fun w hw => inner_fderiv_radialSqueeze_pos hδ hδ₁ isSqueezeWeight_one 0 v hw)
      ((isPositiveFrame_pair (g := fun j => EuclideanSpace.single j (1 : ℝ)) rfl rfl).2
        (by simp [SmoothDisc.cross]))
  set g : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
    fun p => planeCoords (f p.1 0) (f p.1 1)
  have hg := isPositiveHalfPlaneChart_planeCoords hfs hfinj hf0 hfpos
  have hgv : ∀ p, (g p).1 = f p.1 := fun p => val_planeCoords ((hf0 p.1).2 p.2)
  have hmem : ∀ p, g p ∈ e.target ∩ e.symm ⁻¹' W := fun p => hUN <| hρU <| by
    show dist (g p).1 (e x).1 < ρ
    rw [hgv, dist_eq_norm, show (e x).1 = a from rfl, hf, add_sub_cancel_left]
    have := norm_radialSqueeze_sub_lt hδ (0 : EuclideanSpace ℝ (Fin 2)) p.1
    rw [sub_zero] at this
    exact this.trans_le (min_le_left _ _)
  set ψ := e.symm ∘ g with hψ
  have hψs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ :=
    contMDiffOn_chart_symm.comp_contMDiff hg.2.1 fun p => (hmem p).1
  have hψe : Topology.IsOpenEmbedding ψ := by
    refine .of_continuous_injective_isOpenMap hψs.continuous
      (fun p q h => hg.1.injective (e.symm.injOn (hmem p).1 (hmem q).1 h)) fun O hO => ?_
    rw [hψ, image_comp]
    exact e.symm.isOpen_image_of_subset_source (hg.1.isOpenMap O hO)
      (image_subset_iff.2 fun p _ => (hmem p).1)
  have hbij : ∀ p, Bijective (differential (𝓡∂ 2) (𝓡∂ 2) ψ p) := fun p => by
    have hes : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e.symm (g p) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ x) (hmem p).1
    rw [hψ, differential_comp hes (hg.2.1.mdifferentiableAt (by simp))]
    exact ((OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      (mdifferentiable_chart x).symm (hmem p).1)).comp (hg.bijective_differential p)
  have hψ0 : ψ (halfPlanePoint 0) = x := by
    have : g (halfPlanePoint 0) = e x := Subtype.ext <| by
      rw [hgv, val_halfPlanePoint (by simp)]
      show a + radialSqueeze δ (fun _ => (1 : ℝ)) 0 _ = a
      rw [show (!₂[(0 : EuclideanSpace ℝ (Fin 3)) 0, (0 : EuclideanSpace ℝ (Fin 3)) 1] :
        EuclideanSpace ℝ (Fin 2)) = 0 by ext i; fin_cases i <;> simp]
      simp [radialSqueeze]
    rw [hψ, comp_apply, this, e.left_inv (mem_chart_source _ x)]
  have : PreconnectedSpace (EuclideanHalfSpace 2) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_halfSpace_ge
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.isLinear) 0).isPreconnected
  have hconn : ∀ o', PreservesOrientationAt (ManifoldOrientation.halfSpace 2) o' ψ
      (halfPlanePoint 0) → IsOrientationPreserving (ManifoldOrientation.halfSpace 2) o' ψ :=
    fun o' h v => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hψs y).of_le (by simp)) (fun y _ => hbij y) (mem_univ _) h (mem_univ v)
  rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.halfSpace 2) (o' := o)
    (hbij (halfPlanePoint 0)) with h | h
  · exact ⟨ψ, isPositiveHalfPlaneChart_of_isOrientationPreserving hψe hψs (hconn o h), hψ0,
      fun p => (hmem p).2⟩
  · set R := halfPlaneMap edgeFlip
    have hR2 : ∀ p, R (R p) = p := fun p => (𝓡∂ 2).injective <| by
      rw [coe_halfPlaneMap mapsTo_edgeFlip, coe_halfPlaneMap mapsTo_edgeFlip, edgeFlip_edgeFlip]
    have hRs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ R :=
      contMDiff_halfPlaneMap_of_contDiff edgeFlip.contDiff mapsTo_edgeFlip
    let Re : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 :=
      { toFun := R, invFun := R, left_inv := hR2, right_inv := hR2,
        continuous_toFun := hRs.continuous, continuous_invFun := hRs.continuous }
    refine ⟨ψ ∘ R, isPositiveHalfPlaneChart_of_isOrientationPreserving
      (hψe.comp Re.isOpenEmbedding) (hψs.comp hRs) (fun v => ?_), ?_, fun p => (hmem _).2⟩
    · exact PreservesOrientationAt.comp (preservesOrientationAt_neg_left_iff.2 (hconn _ h _))
        (preservesOrientationAt_edgeFlip v) (hψs.mdifferentiableAt (by simp))
        (hRs.mdifferentiableAt (by simp))
    · rw [comp_apply, show R (halfPlanePoint 0) = halfPlanePoint 0 from ?_, hψ0]
      refine (𝓡∂ 2).injective ?_
      rw [coe_halfPlaneMap mapsTo_edgeFlip]
      show edgeFlip (halfPlanePoint 0).1 = (halfPlanePoint 0).1
      rw [val_halfPlanePoint (by simp)]
      ext i
      fin_cases i <;> simp

end Canon.Skein

end
