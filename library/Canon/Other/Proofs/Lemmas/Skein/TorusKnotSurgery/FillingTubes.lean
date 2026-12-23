import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.ModelTubeSmooth
import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Symmetry
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.TubeOrientation
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.Shell

/-!
# Tubes about the two axes of the model torus knot

The two great circles that the model of `T(2, 2n + 1)` winds round have thin tubes apart from each
other and from the tube of the knot; with the new solid torus they are the three tubes of a
filling.

## Main definitions

* `Canon.TwoStrandTorusKnot.axisTube`, `Canon.TwoStrandTorusKnot.otherAxisTube`
* `Canon.TwoStrandTorusKnot.fillingTubes`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace Canon

namespace TwoStrandTorusKnot

/-- The standard tube of the sphere is smooth. -/
lemma contMDiff_standardTubeMap :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ standardTubeMap := fun p => by
  obtain ⟨v, rfl⟩ : ∃ v, solidTorusCoord v = p :=
    ⟨!₂[Complex.arg p.1, p.2.re, p.2.im],
      Prod.ext (by simp [solidTorusCoord, Circle.exp_arg]) (by simp [solidTorusCoord])⟩
  refine (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).contMDiffAt_comp_iff_o.1 ?_
  rw [show standardTubeMap ∘ solidTorusCoord = toSphereThree ∘ standardTubeChart from
    funext fun w => (toSphereThree_ofSphereThree (standardTubeMap_ne_northPole _)).symm]
  exact (contMDiff_toSphereThree _).comp v contDiff_standardTubeChart.contMDiff.contMDiffAt

/-- The standard tube of the sphere preserves the orientation. -/
lemma isOrientationPreserving_standardTubeMap :
    IsOrientationPreserving SolidTorus.orientation (ManifoldOrientation.sphere 3)
      standardTubeMap := fun p => by
  obtain ⟨v, rfl⟩ : ∃ v, solidTorusCoord v = p :=
    ⟨!₂[Complex.arg p.1, p.2.re, p.2.im],
      Prod.ext (by simp [solidTorusCoord, Circle.exp_arg]) (by simp [solidTorusCoord])⟩
  refine SolidTorus.preservesOrientationAt_of_solidTorusCoord
    (contMDiff_standardTubeMap.mdifferentiableAt (by simp)) ?_
  rw [show standardTubeMap ∘ solidTorusCoord = toSphereThree ∘ standardTubeChart from
    funext fun w => (toSphereThree_ofSphereThree (standardTubeMap_ne_northPole _)).symm]
  set L := (LinearEquiv.ofBijective (fderiv ℝ standardTubeChart v).toLinearMap
    (bijective_fderiv_standardTubeChart v)).toContinuousLinearEquiv
  have hd : HasFDerivAt standardTubeChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) v :=
    (contDiff_standardTubeChart.differentiable (by simp) v).hasFDerivAt
  refine (preservesOrientationAt_toSphereThree _).comp ?_
    ((contMDiff_toSphereThree _).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  unfold PreservesOrientationAt
  rw [show differential (𝓡 3) (𝓡 3) standardTubeChart v = _ from hd.hasMFDerivAt.mfderiv]
  exact (preservesOrientation_self_iff_det_pos _ _).2 ((isOrientationPreservingAt_iff_det_pos
    (L := L) hd (.of_forall fun _ => continuous_standardTubeChart.continuousAt)).1
      (isOrientationPreservingAt_standardTubeChart v))

/-- The discs shrunk to the radius `1 / 4`. -/
def shrink (x : Circle × ℂ) : Circle × ℂ :=
  ((SolidTorus.tube x).1, (1 / 4 : ℝ) • (SolidTorus.tube x).2)

/-- A shrunk point is nearer than `1 / 4` to the core. -/
lemma norm_shrink_snd_lt (x : Circle × ℂ) : ‖(shrink x).2‖ < 1 / 4 := by
  rw [shrink, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact mul_lt_of_lt_one_right (by norm_num) (SolidTorus.norm_tube_snd_lt_one x)

/-- The shrinking fixes the core. -/
lemma shrink_core (z : Circle) : shrink (z, 0) = (z, 0) := by simp [shrink, SolidTorus.tube]

/-- The shrinking is injective. -/
lemma shrink_injective : Injective shrink := fun _ _ h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact SolidTorus.tube_injective
    (Prod.ext h₁ (smul_right_injective ℂ (by norm_num : (1 / 4 : ℝ) ≠ 0) h₂))

/-- The shrinking of the disc by a positive factor preserves the orientation. -/
lemma isOrientationPreserving_smul_snd {c : ℝ} (hc : 0 < c) :
    IsOrientationPreserving SolidTorus.orientation SolidTorus.orientation
      fun x : Circle × ℂ => (x.1, c • x.2) := fun p => by
  obtain ⟨y, rfl⟩ := SolidTorus.surjective_cover p
  set g : (ℝ × ℂ) →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (c • ContinuousLinearMap.snd ℝ ℝ ℂ)
  refine PreservesOrientationAt.of_comp_right (f := SolidTorus.cover) (x := y)
    (o := SolidTorus.coverManifoldOrientation) (SolidTorus.preserves_orientation_cover y) ?_
    ((contMDiff_fst.prodMk ((contDiff_const_smul c).contMDiff.comp contMDiff_snd)).mdifferentiableAt
      (n := ∞) (by simp)) (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
  rw [show (fun x : Circle × ℂ => (x.1, c • x.2)) ∘ SolidTorus.cover = SolidTorus.cover ∘ g from
    rfl]
  refine PreservesOrientationAt.comp (o' := SolidTorus.coverManifoldOrientation)
    (SolidTorus.preserves_orientation_cover _) ?_
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
    g.differentiableAt.mdifferentiableAt
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) g y).toLinearMap
    SolidTorus.coverOrientation SolidTorus.coverOrientation
  rw [differential, g.hasFDerivAt.hasMFDerivAt.mfderiv]
  refine (preservesOrientation_self_iff_det_pos _ SolidTorus.coverOrientation).2 ?_
  rw [show g.toLinearMap = LinearMap.id.prodMap (c • LinearMap.id) by ext v <;> simp [g],
    LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id,
    mul_one]
  positivity

/-- A thin tube about the circle of the sphere where the second coordinate vanishes. -/
def axisTube : Circle × ℂ → SphereThree := standardTubeMap ∘ shrink

/-- A thin tube about the circle of the sphere where the first coordinate vanishes. -/
def otherAxisTube : Circle × ℂ → SphereThree := GreatCircle.planeExchange ∘ axisTube

/-- The thin tube about the first circle is a smooth positive embedding. -/
lemma axisTube_spec : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ axisTube ∧ Injective axisTube ∧
    IsOrientationPreserving SolidTorus.orientation (ManifoldOrientation.sphere 3) axisTube := by
  have hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun x : Circle × ℂ => (x.1, (1 / 4 : ℝ) • x.2) :=
    contMDiff_fst.prodMk ((contDiff_const_smul (1 / 4 : ℝ)).contMDiff.comp contMDiff_snd)
  refine ⟨contMDiff_standardTubeMap.comp (hs.comp SolidTorus.contMDiff_tube),
    isOpenEmbedding_standardTubeMap.injective.comp shrink_injective, fun x => ?_⟩
  refine PreservesOrientationAt.comp (isOrientationPreserving_standardTubeMap _) ?_
    (contMDiff_standardTubeMap.mdifferentiableAt (by simp))
    ((hs.comp SolidTorus.contMDiff_tube).mdifferentiableAt (by simp))
  exact PreservesOrientationAt.comp (isOrientationPreserving_smul_snd (by norm_num) _)
    (SolidTorus.isOrientationPreserving_tube x) (hs.mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp))

/-- The thin tube about the second circle is a smooth positive embedding. -/
lemma otherAxisTube_spec : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ otherAxisTube ∧
    Injective otherAxisTube ∧
    IsOrientationPreserving SolidTorus.orientation (ManifoldOrientation.sphere 3) otherAxisTube :=
  ⟨GreatCircle.planeExchange.contMDiff.comp axisTube_spec.1,
    GreatCircle.planeExchange.injective.comp axisTube_spec.2.1, fun x =>
      PreservesOrientationAt.comp (GreatCircle.isOrientationPreserving_planeExchange _)
        (axisTube_spec.2.2 x)
        (GreatCircle.planeExchange.mdifferentiable (by simp) _)
        (axisTube_spec.1.mdifferentiableAt (by simp))⟩

/-- The circle where the first coordinate vanishes is in the range of its thin tube. -/
lemma otherAxis_subset_range :
    (range fun z : Circle => SphereThree.swapCoords (standardTubeMap (z, 0))) ⊆
      range otherAxisTube := by
  rintro _ ⟨z, rfl⟩
  refine ⟨(z, 0), ?_⟩
  show GreatCircle.planeExchange (standardTubeMap (shrink (z, 0))) = _
  rw [shrink_core]
  refine SphereThree.ext_coord ?_ ?_ <;>
    simp [SphereThree.swapCoords, GreatCircle.planeExchange, GreatCircle.coe_sphereDiffeo,
      GreatCircle.planeExchangeIsometry_apply, SphereThree.firstCoord, SphereThree.secondCoord,
      SphereThree.ofCoords, SphereThree.mk']

variable {M : Type*}

/-- The three tubes of a filling: the two thin axes carried by the map of the complement of the
knot, and the new solid torus. -/
def fillingTubes (ψ : SphereThree → M) (σ : Circle × ℂ → M) : Fin 3 → Circle × ℂ → M :=
  ![ψ ∘ axisTube, ψ ∘ otherAxisTube, σ]

end TwoStrandTorusKnot

end Canon

end
