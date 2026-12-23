/-
The component that meets the boundary of a surface associated to an ideal point.
-/
import Canon.Bridge.Proofs.Knot.ExteriorAtlas
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.MarkedSurfaceOfLevel

/-!
# A boundary-meeting component of a surface in the exterior of a knot

A component of a smooth two-sided surface in the oriented exterior of a knot carries an oriented
smooth structure; if the surface meets the boundary torus in curves of slope `p / q`, so does
some component.

## Main results

* `StandardForms.NewtonPolygon.exists_orientedExteriorAtlas`.
* `StandardForms.NewtonPolygon.isOrientableB_of_isSmoothTwoSidedSurface`.
* `StandardForms.NewtonPolygon.exists_component_hasSlopeCurves`.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace StandardForms.NewtonPolygon

/-- The exterior of a tube of a knot of the 3-sphere is an oriented smooth manifold with
boundary. -/
theorem exists_orientedExteriorAtlas
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior)
      (_ : IsManifold (𝓡∂ 3) ∞ ↥T.exterior),
      Nonempty (Canon.ManifoldOrientation (𝓡∂ 3) ↥T.exterior) := by
  have hl := T.isLocalDiffeomorph_circleTube 0
  obtain ⟨H, hH, hreg, -, hpos⟩ := Canon.exists_tubeLevel (T.isOpenEmbedding_circleTube 0)
    hl.contMDiff fun p => ((hl p).mfderivToContinuousLinearEquiv (by simp)).injective
  have hset : {x | 0 ≤ H x} = T.exterior := by
    rw [← T.knotExterior_solidTorus]
    ext x
    rw [mem_ofPred_eq, hpos]
    simp only [Canon.knotExterior, Canon.tubeExterior, iUnion_const, mem_compl_iff]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : ℂ)), hp, rfl⟩
  have hside : Canon.Chartwise.IsCompactSide H :=
    ⟨hH, hreg, by rw [hset]; exact T.isCompact_exterior⟩
  rw [← hset]
  obtain ⟨cs, hM, hval, -, hinv⟩ := hside.exists_sideManifold
  exact ⟨cs, hM, Canon.Chartwise.nonempty_orientation_side
    (Manifold.sphereOrientation 3).toOther hval hinv⟩

/-- A compact smooth two-sided surface in an oriented 3-manifold is an orientable manifold with
boundary. -/
theorem isOrientableB_of_isSmoothTwoSidedSurface {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}
    (hS : Canon.IsSmoothTwoSidedSurface S) (hSc : IsCompact S)
    (o : Canon.ManifoldOrientation (𝓡∂ 3) M) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S),
      Manifold.IsOrientableB (𝓡∂ 2) S := by
  obtain ⟨T, e, -, -⟩ := hS.exists_markedSurface hSc o
  have hp : IsLocalHomeomorph (e.symm : S → T.carrier) := e.symm.isLocalHomeomorph
  let cs : ChartedSpace (EuclideanHalfSpace 2) S := hp.pullbackChartedSpace
  have hM : IsManifold (𝓡∂ 2) ∞ S := hp.isManifold_pullbackChartedSpace (𝓡∂ 2) ∞
  have hd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (e.symm : S → T.carrier) :=
    hp.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 2) ∞
  refine ⟨cs, inferInstance, ⟨Manifold.Orientation.ofOther
    (T.orientation.comap e.symm (hd.contMDiff.of_le (by simp)) fun x => ?_)⟩⟩
  exact (hd.mfderivToContinuousLinearEquiv (by simp) x).bijective

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A surface that meets the boundary torus in slope curves has a component that does. -/
theorem exists_component_hasSlopeCurves (T : Knot.Tube K) {S : Set ↥T.exterior} {p q : ℤ}
    (h : T.HasSlopeCurves (Subtype.val '' S) p q) :
    ∃ x ∈ S, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0 ∧
      T.HasSlopeCurves (Subtype.val '' connectedComponentIn S x) p q := by
  obtain ⟨-, ⟨x, hx, rfl⟩, hxT⟩ := h.1
  refine ⟨x, hx, hxT, ⟨_, ⟨x, mem_connectedComponentIn hx, rfl⟩, hxT⟩, ?_⟩
  rintro y ⟨⟨z, hz, rfl⟩, hzT⟩
  have hzS : z ∈ S := connectedComponentIn_subset S x hz
  convert h.2 (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ⟨⟨z, hzS, rfl⟩, hzT⟩ using 1
  refine Subset.antisymm (connectedComponentIn_mono _
    (inter_subset_inter_left _ (image_mono (connectedComponentIn_subset S x)))) ?_
  set C := connectedComponentIn (Subtype.val '' S ∩ T.boundaryTorus 0)
    (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hC : C ⊆ Subtype.val '' S ∩ T.boundaryTorus 0 := connectedComponentIn_subset _ _
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨⟨z, hzS, rfl⟩, hzT⟩) fun w hw => ?_
  obtain ⟨⟨w', hw', rfl⟩, hwT⟩ := hC hw
  refine ⟨⟨w', ?_, rfl⟩, hwT⟩
  rw [connectedComponentIn_eq hz]
  refine IsPreconnected.subset_connectedComponentIn ?_
    (show z ∈ Subtype.val ⁻¹' C from mem_connectedComponentIn ⟨⟨z, hzS, rfl⟩, hzT⟩)
    (fun u hu => Subtype.val_injective.mem_set_image.1 (hC hu).1) hw
  refine IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
  rw [image_preimage_eq_of_subset]
  · exact isPreconnected_connectedComponentIn
  · intro u hu
    obtain ⟨u', -, rfl⟩ := (hC hu).1
    exact mem_range_self u'

end StandardForms.NewtonPolygon
