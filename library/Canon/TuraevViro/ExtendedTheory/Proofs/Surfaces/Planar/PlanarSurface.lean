/-
Surfaces with boundary that are mapped regularly and injectively to the plane.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.PuncturedNeighbourhood
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Triangulation.PositiveOrdering
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Planar surfaces

Punctured neighbourhoods in surfaces are connected; when a surface embeds regularly in the plane
its inner points are those over inner points of the image, and a parametrisation of a piece of it
is differentiable and positive as soon as it is so in the plane.

## Main results

* `TuraevViro.Surfaces.exists_preconnected_punctured`: the punctured neighbourhoods.
* `TuraevViro.Surfaces.isInteriorPoint_iff_mem_interior_range`: the inner points.
* `TuraevViro.Surfaces.preserves_iff_det_pos`: positivity is read in the plane.
-/

open Function Set Manifold Module
open scoped Topology Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

/-- A punctured disc of the plane is connected. -/
theorem isPreconnected_ball_diff (z : ℂ) (r : ℝ) : IsPreconnected (Metric.ball z r \ {z}) := by
  have h : Metric.ball z r \ {z} =
      (fun q : ℝ × ℝ => z + q.1 * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨hw, hne⟩
      exact ⟨(‖w - z‖, (w - z).arg), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 hne),
        by simpa [dist_eq_norm] using hw⟩, mem_univ _⟩,
        by simp [Complex.norm_mul_exp_arg_mul_I]⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h0, hr⟩, -⟩, rfl⟩
      refine ⟨by simp [dist_eq_norm, Complex.norm_exp_ofReal_mul_I, abs_of_pos h0, hr], fun e => ?_⟩
      simp [Complex.exp_ne_zero, h0.ne'] at e
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Punctured neighbourhoods in a surface are connected and not empty. -/
theorem exists_preconnected_punctured [IsManifold (𝓡∂ 2) 1 X] (x : X) {U : Set X}
    (hU : U ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V \ {x}) ∧ (V \ {x}).Nonempty := by
  obtain ⟨V, hV, hVU, hconn⟩ : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V \ {x}) := by
    by_cases hx : (𝓡∂ 2).IsInteriorPoint x
    · set φ := planarChart (𝓡∂ 2) x
      have hxs : x ∈ φ.source := mem_planarChart_source.2 ⟨mem_chart_source _ x, hx⟩
      have hN : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ x) := Filter.inter_mem
        (φ.open_target.mem_nhds (φ.map_source hxs))
        ((φ.continuousAt_symm (φ.map_source hxs)).preimage_mem_nhds (by rwa [φ.left_inv hxs]))
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hN
      refine ⟨φ.symm '' Metric.ball (φ x) r, (φ.isOpen_image_symm_of_subset_target
        Metric.isOpen_ball fun w hw => (hb hw).1).mem_nhds
          ⟨φ x, Metric.mem_ball_self hr, φ.left_inv hxs⟩, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact (hb hw).2
      · have himg : φ.symm '' Metric.ball (φ x) r \ {x} =
            φ.symm '' (Metric.ball (φ x) r \ {φ x}) := by
          ext y
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hne⟩
            exact ⟨w, ⟨hw, fun e => hne (by rw [mem_singleton_iff] at e ⊢; rw [e, φ.left_inv hxs])⟩,
              rfl⟩
          · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
            exact ⟨⟨w, hw, rfl⟩, fun e => hne (by
              rw [mem_singleton_iff] at e ⊢; rw [← e, φ.right_inv (hb hw).1])⟩
        rw [himg]
        exact (isPreconnected_ball_diff _ r).image _
          (φ.continuousOn_symm.mono fun w hw => (hb hw.1).1)
    · have hb : x ∈ TopManifold.boundary 2 X := by
        rw [TopManifold.boundary_eq_modelBoundary]
        exact (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_left hx
      obtain ⟨V, hVU, hV, hc⟩ := TopManifold.exists_nhds_isPreconnected_diff_singleton hb hU
      exact ⟨V, hV, hVU, hc⟩
  refine ⟨V, hV, hVU, hconn, ?_⟩
  -- surfaces have no isolated points
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
  have hx : ({x} : Set X) ∈ 𝓝 x := Filter.mem_of_superset hV hemp
  set e := chartAt (EuclideanHalfSpace 2) x
  have hopen : IsOpen ({x} : Set X) := isOpen_iff_mem_nhds.2 fun y hy => (mem_singleton_iff.1 hy) ▸ hx
  have ho := e.isOpen_image_of_subset_source hopen
    (singleton_subset_iff.2 (mem_chart_source _ x))
  rw [image_singleton] at ho
  obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.1 ho
  have hxt : (e x).1 ∈ t := (hte ▸ mem_singleton (e x) :)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ht _ hxt
  let c : EuclideanHalfSpace 2 := ⟨(e x).1 + (r / 2) • EuclideanSpace.single 0 (1 : ℝ), by
    simpa using add_nonneg (e x).2 (half_pos hr).le⟩
  have hc : c ∈ Subtype.val ⁻¹' t := hb (by
    simp [c, dist_eq_norm, norm_smul, abs_of_pos hr]
    linarith)
  rw [hte] at hc
  have := congrArg (fun v : EuclideanHalfSpace 2 => v.1 0) (mem_singleton_iff.1 hc)
  simp [c] at this
  linarith

/-- An inner point of a surface embedded in the plane lies over an inner point of the image, and
conversely. -/
theorem isInteriorPoint_iff_mem_interior_range [CompactSpace X] [IsManifold (𝓡∂ 2) 1 X]
    {j : X → EuclideanSpace ℝ (Fin 2)} (hj : Continuous j) (hji : Injective j) (x : X) :
    (𝓡∂ 2).IsInteriorPoint x ↔ j x ∈ interior (range j) := by
  constructor
  · intro hx
    set φ := planarChart (𝓡∂ 2) x
    have hxs : x ∈ φ.source := mem_planarChart_source.2 ⟨mem_chart_source _ x, hx⟩
    have hopen : IsOpen ((j ∘ φ.symm) '' φ.target) :=
      isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two
        Complex.finrank_real_complex finrank_euclideanSpace_fin φ.open_target
        (hj.comp_continuousOn φ.continuousOn_symm) fun a ha b hb e => φ.symm.injOn ha hb (hji e)
    refine interior_maximal (image_subset_range _ _ |>.trans (range_comp_subset_range _ _)) hopen ?_
    exact ⟨φ x, φ.map_source hxs, congrArg j (φ.left_inv hxs)⟩
  · intro hx
    set O := j ⁻¹' interior (range j)
    have hO : IsOpen O := isOpen_interior.preimage hj
    have hF : Topology.IsOpenEmbedding fun z : O => j z := by
      refine ⟨(hj.isClosedEmbedding hji).isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
      have : range (fun z : O => j z) = interior (range j) := by
        ext w
        refine ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hw => ?_⟩
        obtain ⟨z, rfl⟩ := interior_subset hw
        exact ⟨⟨z, hw⟩, rfl⟩
      rw [this]
      exact isOpen_interior
    have : Nonempty O := ⟨⟨x, hx⟩⟩
    have hnb := TopManifold.notMem_boundary_of_mem_source
      (hF.toOpenPartialHomeomorph fun z : O => j z) (x := (⟨x, hx⟩ : O)) (by simp)
    rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (hO.isOpenEmbedding_subtypeVal) (x := (⟨x, hx⟩ : O)), TopManifold.boundary_eq_modelBoundary]
      at hnb
    exact (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right hnb

/-- A continuous map of an open set of the plane into a surface is differentiable where it is
differentiable after an immersion of the surface into the plane. -/
theorem mdifferentiableAt_of_comp [IsManifold (𝓡∂ 2) 1 X]
    {j : X → EuclideanSpace ℝ (Fin 2)} (hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j)
    (hjb : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x))
    {D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))} {F : D → X} (hF : Continuous F)
    {t : D} (hint : (𝓡∂ 2).IsInteriorPoint (F t))
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hG : ∀ s : D, j (F s) = G s) (hd : DifferentiableAt ℝ G t.1) :
    MDifferentiableAt (𝓡 2) (𝓡∂ 2) F t := by
  set φ := extChartAt (𝓡∂ 2) (F t)
  set z₀ := φ (F t)
  have hz₀ : z₀ ∈ interior φ.target := by
    exact (mem_planarChart_source.2 ⟨mem_chart_source _ _, hint⟩ :
      F t ∈ (planarChart (𝓡∂ 2) (F t)).source).2
  have hR : range (𝓡∂ 2) ∈ 𝓝 z₀ := mem_interior_iff_mem_nhds.1 hint
  have hsymm : ContMDiffAt (𝓡 2) (𝓡∂ 2) 1 φ.symm z₀ :=
    (contMDiffWithinAt_extChartAt_symm_range (F t) (interior_subset hz₀)).contMDiffAt hR
  set ψ := j ∘ φ.symm
  have hψ : ContDiffAt ℝ 1 ψ z₀ := contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp z₀ (hj _) hsymm)
  have hbij : Bijective (fderiv ℝ ψ z₀) := by
    have h := hjb (F t)
    rw [((hj (F t)).mdifferentiableAt one_ne_zero).mfderiv] at h
    rw [fderivWithin_of_mem_nhds hR] at h
    simp only [writtenInExtChartAt, ψ, φ, z₀, Function.comp_def, chartAt_self_eq, mfld_simps] at h ⊢
    exact h
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (fderiv ℝ ψ z₀).toLinearMap hbij).toContinuousLinearEquiv
  have hA : HasFDerivAt ψ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) z₀ :=
    (hψ.differentiableAt one_ne_zero).hasFDerivAt
  set loc := hψ.localInverse hA one_ne_zero
  have hψz : ψ z₀ = G t.1 := by
    simp only [ψ, Function.comp_apply, z₀, φ]
    rw [extChartAt_to_inv, hG]
  have hloc0 : loc (G t.1) = z₀ := hψz ▸ hψ.localInverse_apply_image hA one_ne_zero
  have hsrc : ∀ᶠ s in 𝓝 t, F s ∈ φ.source :=
    hF.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (F t))
  have hleft : ∀ᶠ s in 𝓝 t, loc (ψ (φ (F s))) = φ (F s) :=
    ((continuousAt_extChartAt (F t)).comp hF.continuousAt).eventually
      (hψ.hasStrictFDerivAt' hA one_ne_zero).eventually_left_inverse
  have heq : F =ᶠ[𝓝 t] φ.symm ∘ (loc ∘ G) ∘ Subtype.val := by
    filter_upwards [hsrc, hleft] with s hs hl
    simp only [Function.comp_apply, ← hG s]
    simp only [ψ, Function.comp_apply, φ.left_inv hs] at hl
    rw [hl, φ.left_inv hs]
  refine MDifferentiableAt.congr_of_eventuallyEq ?_ heq
  have hval : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : D → _) t :=
    (contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero
  have hlocG : DifferentiableAt ℝ (loc ∘ G) t.1 := by
    refine DifferentiableAt.comp _ ?_ hd
    rw [← hψz]
    exact (hψ.to_localInverse hA one_ne_zero).differentiableAt one_ne_zero
  refine MDifferentiableAt.comp t ?_ (hlocG.mdifferentiableAt.comp t hval)
  simp only [Function.comp_apply, hloc0]
  exact hsymm.mdifferentiableAt one_ne_zero

/-- A parametrisation is positive exactly when its reading in the plane is. -/
theorem preserves_iff_det_pos [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X}
    {j : X → EuclideanSpace ℝ (Fin 2)} (hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j)
    (hpres : o.Preserves (Orientation.euclidean 2) j)
    {D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))} {F : D → X} (hF : Continuous F)
    (hFi : Injective F) {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hG : ∀ s : D, j (F s) = G s)
    {L : D → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : ∀ s : D, HasFDerivAt G (L s) s.1) :
    ((Orientation.euclidean 2).restrictOpens D).Preserves o F ↔
      ∀ s, 0 < LinearMap.det (L s).toLinearMap := by
  have hjb : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x) := fun x => by
    obtain ⟨A, hA, -⟩ := hpres x
    rw [show ⇑(mfderiv (𝓡∂ 2) (𝓡 2) j x) = A from funext fun v => (hA v).symm]
    exact A.bijective
  have hval : ∀ t : D, MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : D → _) t := fun t =>
    (contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero
  have hjd : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡 2) j x := fun x => (hj x).mdifferentiableAt one_ne_zero
  have hFd : ∀ t, MDifferentiableAt (𝓡 2) (𝓡∂ 2) F t := fun t =>
    mdifferentiableAt_of_comp hj hjb hF
      (isInteriorPoint_of_continuous_injective (I := 𝓡 2) hF hFi
        BoundarylessManifold.isInteriorPoint)
      hG (hL t).differentiableAt
  have hval' := Orientation.restrictOpens_preserves (Orientation.euclidean 2) D
  have hdet : ∀ t : D, (((Orientation.euclidean 2).restrictOpens D).PreservesAt
      (Orientation.euclidean 2) (G ∘ Subtype.val) t ↔ 0 < LinearMap.det (L t).toLinearMap) := by
    intro t
    have hGd := (hL t).differentiableAt.mdifferentiableAt
    have key : (Orientation.euclidean 2).PreservesAt (Orientation.euclidean 2) G t.1 ↔
        0 < LinearMap.det (L t).toLinearMap := by
      rw [Orientation.euclidean_preservesAt_iff_det_pos, (hL t).fderiv,
        ← Orientation.basisFun_det_apply_single]
      rfl
    refine ⟨fun h => key.1 ?_, fun h => (key.2 h).comp (hval' t) hGd (hval t)⟩
    exact Orientation.PreservesAt.of_comp_right (hval' t) h hGd (hval t)
  refine ⟨fun h s => (hdet s).1 ?_, fun h t => ?_⟩
  · refine ((hpres (F s)).comp (h s) (hjd _) (hFd s)).congr_of_eventuallyEq ?_
    exact .of_forall hG
  · refine Orientation.PreservesAt.of_comp_left (hpres (F t)) ?_ (hjd _) (hFd t)
    exact ((hdet t).2 (h t)).congr_of_eventuallyEq (.of_forall fun s => (hG s).symm)

end Surface

end TuraevViro.Surfaces
