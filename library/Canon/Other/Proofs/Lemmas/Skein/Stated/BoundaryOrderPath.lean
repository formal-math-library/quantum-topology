import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeMotion

/-!
# The order along an edge under moving points

Two points that move continuously along one boundary edge of a circle with a marked point without
meeting keep their order along the boundary.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {S : MarkedSurface}

/-- Points moving on one edge without meeting keep their order along the boundary. -/
theorem boundaryPrecedes_of_paths {γ δ : ℝ → S.punctured} (hγ : ContinuousOn γ (Icc 0 1))
    (hδ : ContinuousOn δ (Icc 0 1)) (hm : HasMarkedCircle (γ 0))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, SameBoundaryEdge (γ 0) (γ s) ∧ SameBoundaryEdge (γ 0) (δ s))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, γ s ≠ δ s) (h : S.BoundaryPrecedes (γ 0).1 (δ 0).1) :
    S.BoundaryPrecedes (γ 1).1 (δ 1).1 := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨ψ, hψ, hr⟩ := exists_edgeChart_compact (he 0 hI0).1.mem_boundary hm
    ((isCompact_Icc.image_of_continuousOn hγ).union (isCompact_Icc.image_of_continuousOn hδ))
    (by rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩); exacts [(he s hs).1, (he s hs).2])
  have key : ∀ c : ℝ → S.punctured, ContinuousOn c (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, SameBoundaryEdge (γ 0) (c s) ∧ c s ∈ range ψ) →
      ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ψ (edgePoint (v s)) = c s := by
    intro c hc hmem
    choose! v hv using fun s hs => hψ.eq_edgePoint (hmem s hs).1.symm.mem_boundary (hmem s hs).2
    refine ⟨v, ?_, hv⟩
    have h1 : ContinuousOn (fun s => edgePoint (v s)) (Icc 0 1) :=
      hψ.1.isEmbedding.continuousOn_iff.2 (hc.congr hv)
    have h2 : Continuous fun p : EuclideanHalfSpace 2 => p.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    exact (h2.comp_continuousOn h1).congr fun s _ => by simp [edgePoint_val]
  obtain ⟨v, hvc, hv⟩ := key γ hγ fun s hs =>
    ⟨(he s hs).1, hr (mem_insert_of_mem _ (.inl (mem_image_of_mem _ hs)))⟩
  obtain ⟨w, hwc, hw⟩ := key δ hδ fun s hs =>
    ⟨(he s hs).2, hr (mem_insert_of_mem _ (.inr (mem_image_of_mem _ hs)))⟩
  rw [← hv 0 hI0, ← hw 0 hI0, hψ.boundaryPrecedes_iff (hm.of_sameBoundaryEdge
    (by rw [hv 0 hI0]; exact (he 0 hI0).1))] at h
  rw [← hv 1 hI1, ← hw 1 hI1]
  refine hψ.boundaryPrecedes (lt_of_not_ge fun hle => ?_)
  obtain ⟨s, hs, hs'⟩ := isPreconnected_Icc.intermediate_value₂ hI0 hI1 hwc hvc h.le hle
  exact hne s hs (by rw [← hv s hs, ← hw s hs, hs'])

end Canon.Skein
