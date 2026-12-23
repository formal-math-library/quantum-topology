import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.TubeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeToCore

/-!
# The cores of the tubes of a framed link

The tubes of a framed link in a three-manifold, read on the cover, are a positive tube system, and
their cores framed by the longitudes form a banded link.

## Main results

* `Canon.IsFramedLinkTubes.preservesOrientationAt_tubeCover`
* `Canon.IsFramedLinkTubes.exists_straightCores`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {n : ℕ}
  {θ : Fin n → Circle × ℂ → M}

namespace IsFramedLinkTubes

/-- The tubes of a framed link, read on the cover, form a tube system. -/
theorem isTubeSystem_tubeCover [T2Space M] (h : IsFramedLinkTubes o θ) :
    IsTubeSystem fun i => θ i ∘ Link.tubeCover :=
  isTubeSystem_comp_tubeCover (fun i => (h.tube i).isLocalDiffeomorph)
    (fun i => (h.tube i).isOpenEmbedding.injective) fun i j p q e => by
      by_contra hij
      exact disjoint_left.1 (h.disjoint hij) (mem_range_self p) (e ▸ mem_range_self q)

/-- The tubes of a framed link, read on the cover, are positive. -/
theorem preservesOrientationAt_tubeCover (h : IsFramedLinkTubes o θ) (i : Fin n) (p : ℝ × ℂ) :
    PreservesOrientationAt SolidTorus.coverManifoldOrientation o (θ i ∘ Link.tubeCover) p := by
  let A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity))).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℂ)
  have hA : 0 < LinearMap.det (A : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap := by
    rw [← LinearMap.det_toMatrix SolidTorus.coverBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, SolidTorus.coverBasis, A]
    positivity
  have hAp : PreservesOrientationAt SolidTorus.coverManifoldOrientation
      SolidTorus.coverManifoldOrientation A p := by
    unfold PreservesOrientationAt
    rw [show differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) A p = (A : ℝ × ℂ →L[ℝ] ℝ × ℂ) from
      mfderiv_eq_fderiv.trans A.fderiv]
    exact (preservesOrientation_self_iff_det_pos
      (A : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap SolidTorus.coverOrientation).2 hA
  have hτ : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (θ i) (SolidTorus.cover (A p)) :=
    ((h.tube i).isLocalDiffeomorph _).mdifferentiableAt (by simp)
  rw [show θ i ∘ Link.tubeCover = (θ i ∘ SolidTorus.cover) ∘ A from rfl]
  have hc := SolidTorus.contMDiff_cover.mdifferentiableAt (x := A p) (by simp)
  have h1 : PreservesOrientationAt SolidTorus.coverManifoldOrientation o
      (θ i ∘ SolidTorus.cover) (A p) :=
    PreservesOrientationAt.comp (g := θ i) (f := SolidTorus.cover)
      (SolidTorus.isOrientationPreserving_of_isOrientedTube (h.tube i) _)
      (SolidTorus.preserves_orientation_cover (A p)) hτ hc
  exact PreservesOrientationAt.comp (g := θ i ∘ SolidTorus.cover) (f := A) h1 hAp
    (hτ.comp _ hc) (A : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt

/-- The cores of the tubes of a framed link, framed by the longitudes, are a banded link. -/
theorem exists_straightCores [T2Space M] (h : IsFramedLinkTubes o θ) :
    ∃ (C : FramedLink (𝓡 3) M) (e : Fin n ≃ Fin C.numComponents),
      (∀ j t, C.band (e j) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j ∘ Link.tubeCover)
        ⟨(t, 0), ((0 : ℝ), 1)⟩) ∧ C.image = ⋃ j, coreCircle (θ j) := by
  let C : FramedLink (𝓡 3) M :=
    ⟨n, _, h.isTubeSystem_tubeCover.isFramedLinkBand_straight (c := fun _ => 0)
      (w := fun _ => 1) fun _ => one_ne_zero⟩
  refine ⟨C, Equiv.refl _, fun j t => rfl, Set.ext fun x => ?_⟩
  rw [FramedLink.mem_image, ← tubeCores_comp_tubeCover θ, tubeCores, mem_iUnion]
  rfl

end IsFramedLinkTubes

end Canon

end
