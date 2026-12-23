/-
The oriented smoothing of the boundary of a combinatorial 4-manifold in any normed space.
-/
import Canon.Lemmas.SimplicialComplex.ImageBoundary
import Canon.Lemmas.SimplicialComplex.ImageOrientation
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Smoothing.BoundarySmoothing
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Descent
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Existence of oriented smoothings of the boundary

A finite complex lies in the span of its vertices, which a continuous linear retraction maps onto.
So an oriented smoothing of the boundary there gives one in the space itself.

## Main results

* `Geometry.SimplicialComplex.Orientation.exists_isBoundarySmoothing`
-/

noncomputable section

open Set Filter Topology Function Module Canon
open scoped Manifold ContDiff

namespace Geometry.SimplicialComplex

namespace Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The image of an oriented manifold in finite dimension has an oriented smoothing of its
boundary. -/
theorem exists_isBoundarySmoothing_imageOfInjOn {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F] {K : SimplicialComplex ℝ F}
    (hK : K.IsCombinatorialManifoldWithBoundary 4) (Φ : F →L[ℝ] E) (Ψ : E →L[ℝ] F)
    (hΨ : LeftInverse Ψ.toLinearMap Φ.toLinearMap)
    (oK : (K.imageOfInjOn Φ.toLinearMap hΨ.injective.injOn).Orientation 4) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (h : ((K.imageOfInjOn Φ.toLinearMap hΨ.injective.injOn).boundary 4).space ≃ₜ M),
        oK.IsBoundarySmoothing h o := by
  classical
  obtain ⟨M, iM, cM, mM, o, h₀, hn, hs⟩ :=
    exists_isBoundarySmoothing_of_finiteDimensional
      (Orientation.ofImageOfInjOn Φ.toLinearMap Ψ.toLinearMap hΨ oK) hK
  have hB := boundary_imageOfInjOn K Φ.toLinearMap hΨ.injective 4
  have hbij : BijOn Φ.toLinearMap (K.boundary 4).space
      ((K.imageOfInjOn Φ.toLinearMap hΨ.injective.injOn).boundary 4).space := by
    rw [hB, space_imageOfInjOn]
    exact hΨ.injective.injOn.bijOn_image
  let e := homeomorphOfLinearBijOn (finite_boundary hK.1 4) Φ.toLinearMap Φ.continuous hbij
  have hval : ∀ y, ((e.symm y : (K.boundary 4).space) : F) = Ψ y := fun y => by
    conv_rhs => rw [← e.apply_symm_apply y]
    exact (hΨ _).symm
  refine ⟨M, iM, cM, mM, o, e.symm.trans h₀, hn, fun a u hu hau x hx => ?_⟩
  obtain ⟨hau', hfix⟩ :=
    (isOrderedFace_imageOfInjOn_iff K Φ.toLinearMap Ψ.toLinearMap hΨ _).1 hau
  rw [hB] at hu
  obtain ⟨hu', -⟩ := (isOrderedFace_imageOfInjOn_iff _ Φ.toLinearMap Ψ.toLinearMap hΨ _).1 hu
  rw [Fin.comp_cons] at hau'
  have hx' : (e.symm x : F) ∈ convexHull ℝ (range (Ψ.toLinearMap ∘ u)) := by
    rw [hval, range_comp, ← Ψ.toLinearMap.image_convexHull]
    exact mem_image_of_mem _ hx
  obtain ⟨g, U, hU, hg, hgy, b, hb, hbo⟩ := hs (Ψ a) (Ψ.toLinearMap ∘ u) hu' hau' (e.symm x) hx'
  rw [hval] at hU
  refine ⟨g ∘ Ψ, Ψ ⁻¹' U, Ψ.continuous.continuousAt.preimage_mem_nhds hU,
    hg.comp Ψ.contDiff.contDiffOn fun _ h => h, fun y hy => ?_, b, fun i => (hb i).trans ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hgy (e.symm y) ⟨by rw [hval]; exact hy.1, by
      rw [hval, range_comp, ← Ψ.toLinearMap.image_convexHull]
      exact mem_image_of_mem _ hy.2⟩
    rw [hval] at h2
    exact ⟨h1, h2⟩
  · rw [fderiv_comp (x : E) ((hg.contDiffAt hU).differentiableAt (by simp)) Ψ.differentiableAt,
      Ψ.fderiv, ContinuousLinearMap.comp_apply, hval]
    refine congrArg (fderiv ℝ g (Ψ (x : E))) ?_
    exact (map_sub Ψ _ _).symm
  · refine hbo.trans ?_
    have hsign : (Orientation.ofImageOfInjOn Φ.toLinearMap Ψ.toLinearMap hΨ oK).toFun
        (Fin.cons (Ψ a) (Ψ.toLinearMap ∘ u) : Fin 5 → F) =
          oK.toFun (Fin.cons a u : Fin 5 → E) := by
      refine congrArg oK.toFun (funext fun i => ?_)
      have h := hfix i
      revert h
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hsign]
    rfl

/-- The oriented boundary of a combinatorial 4-manifold has an oriented smoothing. -/
theorem exists_isBoundarySmoothing {W : SimplicialComplex ℝ E} (oW : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (h : (W.boundary 4).space ≃ₜ M), oW.IsBoundarySmoothing h o := by
  classical
  have hVfin : W.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hW.1.biUnion fun s _ => s.finite_toSet
  let F : Submodule ℝ E := Submodule.span ℝ W.vertices
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ hVfin
  have hWF : W.space ⊆ (F : Set E) := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    refine convexHull_min (fun v hv => Submodule.subset_span ?_) F.convex hxs
    exact W.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional F
  have hπx : ∀ x ∈ (F : Set E), ((π x : F) : E) = x := fun x hx =>
    congrArg Subtype.val (hπ ⟨x, hx⟩)
  have hinj : InjOn π.toLinearMap W.space := fun x hx y hy e => by
    have e' : π x = π y := e
    rw [← hπx x (hWF hx), ← hπx y (hWF hy), e']
  have hΨ : LeftInverse π.toLinearMap F.subtypeL.toLinearMap := hπ
  set K := W.imageOfInjOn π.toLinearMap hinj
  have hback : K.imageOfInjOn F.subtypeL.toLinearMap hΨ.injective.injOn = W := by
    refine SimplicialComplex.ext ?_
    change (fun s : Finset F => s.image F.subtypeL) '' ((fun s : Finset E => s.image π) '' W.faces)
      = W.faces
    rw [image_image]
    refine Eq.trans (image_congr fun s hs => ?_) (image_id _)
    rw [Finset.image_image]
    refine Eq.trans (Finset.image_congr fun v hv => ?_) Finset.image_id
    exact hπx v (hWF (W.convexHull_subset_space hs (subset_convexHull ℝ _ hv)))
  have hK : K.IsCombinatorialManifoldWithBoundary 4 :=
    HandleCalculus.Shadow.isCombinatorialManifoldWithBoundary_of_imageOfInjOn (n := 3)
      F.subtypeL.toLinearMap hΨ.injective (finite_faces_imageOfInjOn _ _ _ hW.1)
      (hback.symm ▸ hW)
  revert oW
  rw [← hback]
  exact exists_isBoundarySmoothing_imageOfInjOn hK F.subtypeL π hΨ

end Orientation

end Geometry.SimplicialComplex
