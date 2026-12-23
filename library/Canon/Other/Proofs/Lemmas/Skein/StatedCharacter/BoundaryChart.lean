import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlane
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Column

/-!
# A positive half plane chart carries the edge of the half plane into the boundary

So any two points of the edge of such a chart lie on one boundary edge of the surface.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

lemma IsPositiveHalfPlaneChart.bijective_differential (hψ : IsPositiveHalfPlaneChart o ψ)
    (p : EuclideanHalfSpace 2) : Function.Bijective (differential (𝓡∂ 2) (𝓡∂ 2) ψ p) :=
  StatedCharacter.bijective_of_isPositiveFrame (hψ.2.2 p)

theorem IsPositiveHalfPlaneChart.isBoundaryPoint (hψ : IsPositiveHalfPlaneChart o ψ)
    {p : EuclideanHalfSpace 2} (hp : p.1 0 = 0) : (𝓡∂ 2).IsBoundaryPoint (ψ p) := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  intro hi
  have : Nonempty (EuclideanHalfSpace 2) := ⟨p⟩
  set e := extChartAt (𝓡∂ 2) (ψ p) with he
  set a := e (ψ p) with ha
  set Φ := hψ.1.toOpenPartialHomeomorph ψ with hΦ
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun b => (Φ.symm (e.symm b)).1
  set D := differential (𝓡∂ 2) (𝓡∂ 2) ψ p with hD
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective D.toLinearMap (hψ.bijective_differential p)).toContinuousLinearEquiv
  set f := writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p ψ with hf
  have hfd : HasFDerivWithinAt f (L : _ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (range (𝓡∂ 2)) p.1 := by
    have h := ((hψ.2.1.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt).2
    rwa [show (L : _ →L[ℝ] EuclideanSpace ℝ (Fin 2)) = D from ContinuousLinearMap.ext fun _ => rfl]
  have hea : e.symm a = ψ p := (extChartAt (𝓡∂ 2) (ψ p)).left_inv (mem_extChartAt_source _)
  have hΦp : Φ.symm (ψ p) = p := hψ.1.toOpenPartialHomeomorph_left_inv
  have hga : g a = p.1 := by simp only [g, hea, hΦp]
  have hi' : a ∈ interior (range (𝓡∂ 2)) := hi
  have htarget : e.target ∈ 𝓝 a := by
    have h := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) (ψ p)
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hi')] at h
  have hsymm : ContinuousAt e.symm a := continuousAt_extChartAt_symm (ψ p)
  have hrange : ∀ᶠ b in 𝓝 a, e.symm b ∈ range ψ :=
    hsymm.preimage_mem_nhds (hψ.1.isOpen_range.mem_nhds (hea ▸ mem_range_self p))
  have hg : ContinuousAt g a := by
    refine continuous_subtype_val.continuousAt.comp (ContinuousAt.comp ?_ hsymm)
    rw [hea]
    refine Φ.continuousAt_symm ?_
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self p
  have hfg : ∀ᶠ b in 𝓝 a, f (g b) = b := by
    filter_upwards [hrange, htarget] with b hb ht
    have e1 : (extChartAt (𝓡∂ 2) p).symm (g b) = Φ.symm (e.symm b) := by
      simp only [extChartAt_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
        OpenPartialHomeomorph.refl_apply, Function.id_comp, g]
      exact (𝓡∂ 2).left_inv _
    show e (ψ ((extChartAt (𝓡∂ 2) p).symm (g b))) = b
    rw [e1, show ψ (Φ.symm (e.symm b)) = e.symm b from Φ.right_inv (by simpa [Φ] using hb)]
    exact e.right_inv ht
  have hgd : HasFDerivWithinAt g (L.symm : _ →L[ℝ] EuclideanSpace ℝ (Fin 2)) univ a := by
    refine HasFDerivWithinAt.of_local_left_inverse (t := range (𝓡∂ 2)) ?_ (hga ▸ hfd)
      (mem_univ a) ?_
    · rw [nhdsWithin_univ]
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg
        (.of_forall fun b => ⟨Φ.symm (e.symm b), rfl⟩)
    · rw [nhdsWithin_univ]
      exact hfg
  set c : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hmin : IsLocalMin (fun b => c (g b)) a := .of_forall fun b => by
    show (g a) 0 ≤ (g b) 0
    rw [hga, hp]
    exact (Φ.symm (e.symm b)).2
  have h0 := hmin.hasFDerivAt_eq_zero (c.hasFDerivAt.comp a (hasFDerivWithinAt_univ.1 hgd))
  have := DFunLike.congr_fun h0 (L (EuclideanSpace.single 0 1))
  simp [c] at this

lemma IsPositiveHalfPlaneChart.sameBoundaryEdge (hψ : IsPositiveHalfPlaneChart o ψ)
    {p q : EuclideanHalfSpace 2} (hp : p.1 0 = 0) (hq : q.1 0 = 0) :
    SameBoundaryEdge (ψ p) (ψ q) := by
  have h := mem_image_of_mem ψ (sameBoundaryEdge_halfPlane hp hq)
  refine (isPreconnected_connectedComponentIn.image ψ
    hψ.1.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem ψ (mem_connectedComponentIn ((isBoundaryPoint_halfPlane p).2 hp))) ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact hψ.isBoundaryPoint ((isBoundaryPoint_halfPlane x).1
    (connectedComponentIn_subset ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) p hx))

end Canon.Skein

end
