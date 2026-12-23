import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Neighbourhoods of pieces of an edge that a tangle avoids

A compact set of heights over the edge of a half plane chart that misses all ends of a tangle, or
all ends outside some closed sets of times, has a neighbourhood that misses the tangle at those
times.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}
  {ψ : EuclideanHalfSpace 2 → F}

/-- A compact set over the edge of a chart that misses the ends at the times in `J` has a
neighbourhood that misses the loops and the arcs at the times in `J`. -/
lemma exists_clearance (T : Tangle F) (hψ : IsPositiveHalfPlaneChart o ψ)
    {J : Fin T.numArcs → Set ℝ} (hJ : ∀ j, IsClosed (J j))
    {C : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hC : IsCompact C) (hedge : ∀ x ∈ C, x.1 0 = 0)
    (hends : ∀ r : T.End, endTime r.2 ∈ J r.1 → ∀ x ∈ C,
      (T.endPoint r).proj ≠ (ψ (planeCoords 0 (x.1 1)), x.2)) :
    ∃ ε > 0, ∀ (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ),
      (∃ x ∈ C, dist v x.1 < ε ∧ dist z x.2 < ε) →
      (∀ j, ∀ u ∈ Icc (0 : ℝ) 1, u ∈ J j →
        (ψ (planeCoords (v 0) (v 1)), z) ≠ (T.arc j u).proj) ∧
      ∀ j u, (ψ (planeCoords (v 0) (v 1)), z) ≠ (T.loop j u).proj := by
  let K : Set (F × ℝ) := (⋃ j, T.componentImage (.inl j)) ∪
    ⋃ j, T.arcCurve j '' (Icc 0 1 ∩ J j)
  have hK : IsClosed K :=
    (isClosed_iUnion_of_finite fun j => T.isClosed_componentImage _).union
      (isClosed_iUnion_of_finite fun j => ((isCompact_Icc.inter_right (hJ j)).image_of_continuousOn
        ((T.contMDiffOn_arcCurve j).continuousOn.mono inter_subset_left)).isClosed)
  let g : EuclideanSpace ℝ (Fin 2) × ℝ → F × ℝ := fun y => (ψ (planeCoords (y.1 0) (y.1 1)), y.2)
  have hg : Continuous g := by
    refine (hψ.1.continuous.comp ?_).prodMk continuous_snd
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    simp only [planeCoords, halfPlanePoint, Function.comp_def]
    fun_prop
  have hsub : C ⊆ (g ⁻¹' K)ᶜ := by
    rintro ⟨v, z⟩ hx hm
    have hgv : g (v, z) = (ψ (planeCoords 0 (v 1)), z) := by
      have e : v 0 = 0 := hedge _ hx
      simp [g, e]
    rw [mem_preimage, hgv] at hm
    have hb : (𝓡∂ 2).IsBoundaryPoint (ψ (planeCoords 0 (v 1))) :=
      hψ.isBoundaryPoint (planeCoords_zero le_rfl)
    rcases hm with hm | hm
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
      have := T.isTangleBand.loop_interior j u
      rw [show (T.loop j u).proj = (ψ (planeCoords 0 (v 1)), z) from hu] at this
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 this hb
    · obtain ⟨j, u, ⟨hu, hju⟩, e⟩ := mem_iUnion.1 hm
      obtain ⟨c, rfl⟩ := T.mem_endTimes_of_boundary j hu (by rw [e]; exact hb)
      exact hends (j, c) hju _ hx e
  obtain ⟨ε, hε, hthick⟩ :=
    hC.exists_thickening_subset_open (hK.preimage hg).isOpen_compl hsub
  refine ⟨ε, hε, fun v z ⟨x, hx, hv, hz⟩ => ?_⟩
  have hm : g (v, z) ∉ K := hthick (Metric.mem_thickening_iff.2
    ⟨x, hx, by rw [Prod.dist_eq]; exact max_lt hv hz⟩)
  exact ⟨fun j u hu hju e => hm (.inr (mem_iUnion.2 ⟨j, u, ⟨hu, hju⟩, e.symm⟩)),
    fun j u e => hm (.inl (mem_iUnion.2 ⟨j, u, e.symm⟩))⟩

end Canon.Skein
