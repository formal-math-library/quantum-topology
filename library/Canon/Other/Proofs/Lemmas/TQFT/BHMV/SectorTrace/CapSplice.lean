import Canon.Other.Proofs.Lemmas.Manifold.CircleSphereTori
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.TubeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Splice
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists

/-!
# A tube spliced with one of the two solid tori of the product of the circle and the sphere

The exterior of the near tube of the product is the far solid torus, so splicing a tube with it
gives the manifold of the tube back.

## Main definitions

* `Canon.TubeSplice.symm`
* `Canon.TubeSplice.capOff`: the product spliced with a tube is the manifold of the tube.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open CircleSurgery (circleTimesSphereManifold)

namespace TubeSplice

variable {M₁ M₂ N : ClosedOrientedManifold 3}

/-- The two manifolds in the other order. -/
def symm (D : TubeSplice M₁ M₂ N) : TubeSplice M₂ M₁ N where
  tube₁ := D.tube₂
  tube₂ := D.tube₁
  isFramedLinkTubes₁ := D.isFramedLinkTubes₂
  isFramedLinkTubes₂ := D.isFramedLinkTubes₁
  map₁ := D.map₂
  map₂ := D.map₁
  isLocalDiffeomorphAt₁ := D.isLocalDiffeomorphAt₂
  isLocalDiffeomorphAt₂ := D.isLocalDiffeomorphAt₁
  preservesOrientationAt₁ := D.preservesOrientationAt₂
  preservesOrientationAt₂ := D.preservesOrientationAt₁
  injOn₁ := D.injOn₂
  injOn₂ := D.injOn₁
  map_tube p hp := by simpa using (D.map_tube (p.1, p.2⁻¹) (inv_ne_zero hp)).symm
  mem_range_of_eq y hy x hx h := by
    obtain ⟨p, rfl⟩ := D.mem_range_of_eq x hx y hy h.symm
    have hp : p.2 ≠ 0 := fun h0 => hx ⟨p.1, congrArg D.tube₁ (Prod.ext rfl h0.symm)⟩
    refine ⟨(p.1, p.2⁻¹), D.injOn₂ ?_ hy ((D.map_tube p hp).symm.trans h.symm)⟩
    rintro ⟨z, hz⟩
    exact inv_ne_zero hp (congrArg Prod.snd
      ((D.isFramedLinkTubes₂.tube (0 : Fin 1)).isOpenEmbedding.injective hz)).symm
  cover := (union_comm _ _).trans D.cover

/-- The near solid torus in the closed oriented product. -/
abbrev capNear : Circle × ℂ → circleTimesSphereManifold.carrier := CircleSurgery.nearTube

/-- The far solid torus in the closed oriented product. -/
abbrev capFar : Circle × ℂ → circleTimesSphereManifold.carrier := CircleSurgery.farTube

open CircleSurgery in
/-- The near solid torus of the product is a positive tube. -/
theorem isFramedLinkTubes_nearTube :
    IsFramedLinkTubes circleTimesSphereManifold.orientation fun _ : Fin 1 => capNear := by
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ capNear := isLocalDiffeomorph_nearTube
  refine ⟨fun _ => IsOrientedTube.of_preservesOrientationAt
    (.of_continuous_injective_isOpenMap hl.contMDiff.continuous nearTube_injective hl.isOpenMap)
    hl rfl fun v => ?_, Subsingleton.pairwise, inferInstance⟩
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v :=
    (UnknotTube.splitEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  have hs : PreservesOrientationAt (standardOrientation 3) SolidTorus.coverManifoldOrientation
      UnknotTube.splitEquiv v := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v = _ from
      ((UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).hasFDerivAt.hasMFDerivAt
        ).mfderiv]
    exact SolidTorus.preservesOrientation_splitEquiv
  exact PreservesOrientationAt.comp (g := capNear)
    (f := SolidTorus.cover ∘ UnknotTube.splitEquiv) (isOrientationPreserving_nearTube _)
    (PreservesOrientationAt.comp (g := SolidTorus.cover) (f := UnknotTube.splitEquiv)
      (o' := SolidTorus.coverManifoldOrientation)
      (SolidTorus.preserves_orientation_cover _) hs
      (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)) hd)
    (hl.mdifferentiable (by simp) _)
    ((SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)).comp v hd)

open CircleSurgery in
/-- The product spliced along its near solid torus with a tube is the manifold of the tube. -/
def capOff {M : ClosedOrientedManifold 3} {t : Circle × ℂ → M.carrier}
    (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t) :
    TubeSplice circleTimesSphereManifold M M :=
  have hfar : ∀ x ∉ coreCircle capNear, x ∈ range capFar := fun x hx => by
    rcases range_nearTube_union_range_farTube.ge (mem_univ x) with ⟨⟨z, w⟩, rfl⟩ | hf
    · rcases eq_or_ne w 0 with rfl | hw
      · exact absurd ⟨z, rfl⟩ hx
      · exact ⟨(z, w⁻¹), (farTube_eq_nearTube_inv z (inv_ne_zero hw)).trans (by rw [inv_inv])⟩
    · exact hf
  have hinv : ∀ p, invFun capFar (capFar p) = p := leftInverse_invFun farTube_injective
  have ht := h.tube (0 : Fin 1)
  have hev : (t ∘ invFun capFar) ∘ capFar = t := funext fun p => congrArg t (hinv p)
  have hfd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ capFar := isLocalDiffeomorph_farTube
  have hfo : IsOrientationPreserving SolidTorus.orientation circleTimesSphereManifold.orientation
      capFar := isOrientationPreserving_farTube
  have hld : ∀ x ∉ coreCircle capNear,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (t ∘ invFun capFar) x := fun x hx => by
    obtain ⟨q, rfl⟩ := hfar x hx
    refine (hfd q).of_comp_right ?_
    rw [hev]
    exact ht.isLocalDiffeomorph q
  { tube₁ := capNear
    tube₂ := t
    isFramedLinkTubes₁ := isFramedLinkTubes_nearTube
    isFramedLinkTubes₂ := h
    map₁ := t ∘ invFun farTube
    map₂ := id
    isLocalDiffeomorphAt₁ := hld
    isLocalDiffeomorphAt₂ := fun x _ => (Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph x
    preservesOrientationAt₁ := fun x hx => by
      obtain ⟨q, rfl⟩ := hfar x hx
      refine PreservesOrientationAt.of_comp_right (hfo q) ?_
        ((hld _ hx).mdifferentiableAt (by simp))
        (hfd.mdifferentiable (by simp) q)
      rw [hev]
      exact SolidTorus.isOrientationPreserving_of_isOrientedTube ht q
    preservesOrientationAt₂ := fun x _ => isOrientationPreserving_id _ x
    injOn₁ := fun x hx y hy e => by
      obtain ⟨p, rfl⟩ := hfar x hx
      obtain ⟨q, rfl⟩ := hfar y hy
      exact congrArg capFar (ht.isOpenEmbedding.injective
        ((congrArg t (hinv p)).symm.trans (e.trans (congrArg t (hinv q)))))
    injOn₂ := injective_id.injOn
    map_tube := fun p hp => by
      show t (invFun capFar (capNear p)) = t (p.1, p.2⁻¹)
      rw [show capNear p = capFar (p.1, p.2⁻¹) by
        rw [capFar, farTube_eq_nearTube_inv p.1 (inv_ne_zero hp), inv_inv], hinv]
    mem_range_of_eq := fun x hx y hy e => by
      obtain ⟨⟨z, w⟩, rfl⟩ := hfar x hx
      replace e : t (z, w) = y := (congrArg t (hinv _)).symm.trans e
      rcases eq_or_ne w 0 with rfl | hw
      · exact absurd ⟨z, e⟩ hy
      · exact ⟨(z, w⁻¹), (farTube_eq_nearTube_inv z hw).symm⟩
    cover := eq_univ_of_forall fun y => by
      by_cases hy : y ∈ coreCircle t
      · obtain ⟨z, rfl⟩ := hy
        refine .inl ⟨farTube (z, 0), ?_, congrArg t (hinv _)⟩
        rintro ⟨u, hu⟩
        exact (farTube_eq_nearTube_iff.1 hu.symm).1 rfl
      · exact .inr ⟨y, hy, rfl⟩ }

end TubeSplice

end Canon

end
