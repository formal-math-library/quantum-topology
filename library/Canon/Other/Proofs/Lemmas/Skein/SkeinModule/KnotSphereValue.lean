import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.KnotExterior
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.ShellCurves
import Canon.Other.Proofs.Lemmas.Skein.Threading.TrivialCircle

/-!
# The skein of a knot complement read in the three-sphere

A link in the complement of a knot is a link in the three-sphere, whose skein module is that of
space, so it has a bracket. This is a linear form on the skein module of the complement. It takes
the value `1` on the empty link, and adding a meridian of the knot multiplies it by
`-A² - A⁻²`: once the knot is forgotten the meridian bounds a disc that the link misses.

## Main definitions

* `Canon.Skein.SpaceBracket.sphereBracket`: the bracket on the skein module of the three-sphere.
* `Canon.Knot.sphereValue`: its restriction to the complement of a knot.

## Main results

* `Canon.Knot.sphereValue_meridianExtension`
* `Canon.Knot.eq_of_isFramingMultiple_of_sphereValue`: a framing factor is fixed by the value.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace SolidTorus

/-- The solid torus shrunk towards its core by the factor `c`. -/
def shrinkFibre (c : ℝ) (p : Circle × ℂ) : Circle × ℂ := (p.1, c • p.2)

lemma contMDiff_shrinkFibre (c : ℝ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (shrinkFibre c) :=
  contMDiff_fst.prodMk ((contDiff_id.const_smul c).contMDiff.comp contMDiff_snd)

lemma injective_shrinkFibre {c : ℝ} (hc : c ≠ 0) : Injective (shrinkFibre c) := fun p q h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact Prod.ext h₁ (smul_right_injective ℂ hc h₂)

lemma isOrientationPreserving_shrinkFibre {c : ℝ} (hc : c ≠ 0) :
    IsOrientationPreserving orientation orientation (shrinkFibre c) := by
  intro y
  obtain ⟨x, rfl⟩ := surjective_cover y
  let g : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap
    (c • ContinuousLinearMap.id ℝ ℂ)
  refine PreservesOrientationAt.of_comp_right (f := cover) (x := x) (o := coverManifoldOrientation)
    (preserves_orientation_cover x) ?_ ((contMDiff_shrinkFibre c).mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp))
  rw [show shrinkFibre c ∘ cover = cover ∘ g from rfl]
  refine PreservesOrientationAt.comp (o' := coverManifoldOrientation)
    (preserves_orientation_cover _) ?_ (contMDiff_cover.mdifferentiableAt (by simp))
    ((g.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) g x).toLinearMap
    coverOrientation coverOrientation
  rw [differential, g.hasFDerivAt.hasMFDerivAt.mfderiv]
  refine (preservesOrientation_self_iff_det_pos _ coverOrientation).2 ?_
  show 0 < LinearMap.det g.toLinearMap
  rw [show g.toLinearMap = LinearMap.id.prodMap (c • LinearMap.id) from rfl,
    LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id,
    mul_one, Complex.finrank_real_complex]
  positivity

end SolidTorus

namespace Skein.SpaceBracket

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The bracket of links in the three-sphere, read in space. -/
def sphereBracket : SkeinModule (ManifoldOrientation.sphere 3) R A →ₗ[R] R :=
  spaceBracket A ∘ₗ (LinearEquiv.ofBijective
    (SkeinModule.map R A contMDiff_toSphereThree toSphereThree_injective
      preservesOrientationAt_toSphereThree)
    (SkeinModule.bijective_map_of_range_eq_compl_singleton finrank_euclideanSpace_fin
      contMDiff_toSphereThree toSphereThree_injective preservesOrientationAt_toSphereThree
      range_toSphereThree)).symm.toLinearMap

theorem sphereBracket_map (x : SkeinModule (standardOrientation 3) R A) :
    sphereBracket A (SkeinModule.map R A contMDiff_toSphereThree toSphereThree_injective
      preservesOrientationAt_toSphereThree x) = spaceBracket A x :=
  congrArg (spaceBracket A) (LinearEquiv.ofBijective_symm_apply_apply _ x)

end Skein.SpaceBracket

namespace Knot

open Skein.SpaceBracket SolidTorus

variable (K : Knot) {R : Type*} [CommRing R] (A : Rˣ)

/-- The value of a skein of the complement of a knot in the three-sphere: the bracket once the
knot is forgotten. -/
def sphereValue : SkeinModule K.complementOrientation R A →ₗ[R] R :=
  sphereBracket A ∘ₗ SkeinModule.map R A contMDiff_subtype_val Subtype.val_injective
    ((ManifoldOrientation.sphere 3).isOrientationPreserving_restrict K.sphereComplement)

variable {K A}

theorem sphereValue_mk (L : FramedLink (𝓡 3) K.sphereComplement) :
    K.sphereValue A (SkeinModule.mk _ R A L) = sphereBracket A (SkeinModule.mk _ R A
      (L.map contMDiff_subtype_val Subtype.val_injective K.injective_mfderiv_val)) :=
  congrArg (sphereBracket A) (SkeinModule.map_mk _ _ _ L)

/-- The empty link has the value `1`. -/
theorem sphereValue_mk_empty :
    K.sphereValue A (SkeinModule.mk _ R A (FramedLink.emptyLink (𝓡 3) K.sphereComplement)) = 1 := by
  rw [sphereValue_mk, ← spaceBracket_empty A, ← sphereBracket_map]
  refine Eq.trans ?_ (congrArg (sphereBracket A) (SkeinModule.map_mk _ _ _ _).symm)
  exact congrArg _ (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
    ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm)))

variable {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ)
  (hcore : range (fun z : Circle => τ (z, 0)) = K.1.image)

/-- A link beside the knot in space has its bracket as value. -/
theorem sphereValue_map_complementInclusion
    (V : FramedLink (𝓡 3) (coreComplement τ)) :
    K.sphereValue A (SkeinModule.mk _ R A (V.map (contMDiff_complementInclusion hτ hcore)
      (complementInclusion_injective hτ hcore)
      (isOrientationPreserving_complementInclusion hτ hcore).injective_mfderiv)) =
      spaceBracket A (SkeinModule.map R A contMDiff_subtype_val Subtype.val_injective
        ((standardOrientation 3).isOrientationPreserving_restrict (coreComplement τ))
        (SkeinModule.mk _ R A V)) := by
  rw [sphereValue_mk, SkeinModule.map_mk, ← sphereBracket_map]
  refine Eq.trans ?_ (congrArg (sphereBracket A) (SkeinModule.map_mk _ _ _ _).symm)
  refine congrArg (sphereBracket A) (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_))
  simp only [FramedLink.support_map, image_image]
  refine image_congr fun v _ => ?_
  rw [← tangentMap_comp_at v (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_complementInclusion hτ hcore).mdifferentiableAt (by simp)),
    ← tangentMap_comp_at v (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))]
  rfl

/-- Adding a meridian of the knot multiplies the value by that of a trivial loop. -/
theorem sphereValue_meridianExtension {L U : FramedLink (𝓡 3) K.sphereComplement}
    (h : K.IsMeridianExtension L U) :
    K.sphereValue A (SkeinModule.mk _ R A U) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * K.sphereValue A (SkeinModule.mk _ R A L) := by
  obtain ⟨τ, hτ, hi, ho, hrange, -, -⟩ := KnotPolynomial.exists_colouredTube A K.2
  have : Subsingleton (Fin K.1.numComponents) := Fin.subsingleton_iff_le_one.2 K.2.le
  let i₀ : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq K.2.symm⟩
  have hcore : range (fun z : Circle => τ (z, 0)) = K.1.image := by
    rw [hrange i₀]
    exact subset_antisymm (subset_iUnion (fun i => range (K.1.curve i)) i₀)
      (iUnion_subset fun i => by rw [Subsingleton.elim i i₀])
  obtain ⟨L', V, ε, hε, hL', hV, hiL, hiU⟩ := h.exists_coreMeridian_union hτ hi ho hcore
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiU, SkeinModule.mk_eq_mk_of_isIsotopic hiL,
    sphereValue_map_complementInclusion hτ hcore,
    sphereValue_map_complementInclusion hτ hcore]
  -- the meridian lies in a thin tube that the link misses
  set τ' := τ ∘ shrinkFibre ε ∘ SolidTorus.tube
  have hs' : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ' :=
    hτ.comp ((contMDiff_shrinkFibre ε).comp contMDiff_tube)
  have hi' : Injective τ' := hi.comp ((injective_shrinkFibre hε.ne').comp tube_injective)
  have ho' : IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) τ' :=
    ho.comp ((isOrientationPreserving_shrinkFibre hε.ne').comp isOrientationPreserving_tube
      ((contMDiff_shrinkFibre ε).mdifferentiable (by simp))
      (contMDiff_tube.mdifferentiable (by simp)))
      (hτ.mdifferentiable (by simp))
      (((contMDiff_shrinkFibre ε).comp contMDiff_tube).mdifferentiable (by simp))
  set Lv := L'.map contMDiff_subtype_val Subtype.val_injective
    ((standardOrientation 3).isOrientationPreserving_restrict
      (coreComplement τ)).injective_mfderiv
  have hout : Lv.image ⊆ SolidTorus.outside τ' := by
    rw [FramedLink.image_map]
    rintro _ hx hc
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := closure_minimal (t := τ '' (univ ×ˢ Metric.closedBall 0 ε))
      (by
        rintro _ ⟨p, rfl⟩
        refine ⟨_, ⟨trivial, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
        show ‖ε • (tube p).2‖ ≤ ε
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_le_of_le_one_right hε.le (norm_tube_snd_lt_one p).le)
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed hc
    exact hL' p (mem_closedBall_zero_iff.1 hp) hx
  obtain ⟨L₀, hL₀⟩ := Lv.exists_map_subtypeVal_eq _ hout
  replace hL₀ := hL₀ Subtype.val_injective
    ((standardOrientation 3).isOrientationPreserving_restrict
      (SolidTorus.outside τ')).injective_mfderiv
  set G := spaceBracket A ∘ₗ (SkeinModule.union₂ R A hs' hi' ho' contMDiff_subtype_val
    Subtype.val_injective ((standardOrientation 3).isOrientationPreserving_restrict
      (SolidTorus.outside τ')) (SolidTorus.disjoint_range_outside τ')).flip
    (SkeinModule.mk _ R A L₀)
  have hempty : G (LensSpace.shellMap R A 1) =
      spaceBracket A (SkeinModule.mk _ R A Lv) := by
    have e : LensSpace.shellMap R A 1 = SkeinModule.mk SolidTorus.orientation R A
        (FramedLink.emptyLink _ _) := by
      rw [SkeinAlgebra.one_eq_mk, shellMap_mk]
      exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
        ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm))
    rw [e]
    show spaceBracket A (SkeinModule.union₂ R A hs' hi' ho' _ _ _ _
      (SkeinModule.mk _ R A _) (SkeinModule.mk _ R A L₀)) = _
    rw [SkeinModule.union₂_mk_empty, SkeinModule.map_mk, hL₀]
  have hmer : G (LensSpace.shellMap R A (Skein.Torus.threaded A 0 1)) =
      spaceBracket A (SkeinModule.map R A contMDiff_subtype_val Subtype.val_injective
        ((standardOrientation 3).isOrientationPreserving_restrict (coreComplement τ))
        (SkeinModule.mk _ R A V)) := by
    rw [Skein.Torus.threaded_of_isCoprime A 0 1 isCoprime_one_right, shellMap_mk]
    show spaceBracket A (SkeinModule.union₂ R A hs' hi' ho' _ _ _ _
      (SkeinModule.mk _ R A _) (SkeinModule.mk _ R A L₀)) = _
    rw [SkeinModule.union₂_mk, SkeinModule.map_mk]
    refine congrArg (spaceBracket A) (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_))
    simp only [FramedLink.support_union, FramedLink.support_map, hV.2, image_union]
    congr 1
    · have hp := isRadialProfile_tubeProfile.const_mul hε
      have e : (Subtype.val : coreComplement τ → EuclideanSpace ℝ (Fin 3)) ∘
          coreShift hτ hi hp = τ' ∘ shell := by
        funext q
        show τ (radialShift _ (shell q)) = τ (shrinkFibre ε (tube (shell q)))
        rw [tube_eq_radialShift (shell_snd_ne_zero q)]
        exact congrArg τ (Prod.ext rfl
          (show (ε * _ / _) • _ = ε • _ • _ by rw [smul_smul, mul_div_assoc]))
      rw [KnotPolynomial.coreMeridian, FramedLink.support_map]
      simp only [image_image]
      refine image_congr fun v _ => ?_
      rw [← tangentMap_comp_at v (hs'.mdifferentiableAt (by simp))
          (contMDiff_shell.mdifferentiableAt (by simp)), ← e,
        ← tangentMap_comp_at v (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
          ((contMDiff_coreShift hτ hi hp).mdifferentiableAt (by simp))]
    · exact (FramedLink.support_map L₀ _ _ _).symm.trans
        ((congrArg FramedLink.support hL₀).trans (FramedLink.support_map L' _ _ _))
  rw [SkeinModule.map_mk (L := L'), ← hmer, shellMap_meridian, map_smul, smul_eq_mul, hempty]
  ring

variable [IsDomain R]

/-- If `A` is no root of unity, two skeins equal up to a framing factor with the same value, not
zero, are equal. -/
theorem eq_of_isFramingMultiple_of_sphereValue (hA : ∀ k : ℤ, (A ^ k = 1) → k = 0)
    {x y : SkeinModule K.complementOrientation R A}
    (h : Skein.IsFramingMultiple K.complementOrientation R A x y)
    (he : K.sphereValue A x = K.sphereValue A y) (hy : K.sphereValue A y ≠ 0) : x = y := by
  obtain ⟨k, hk⟩ := h
  rw [hk, map_smul, smul_eq_mul, mul_eq_right₀ hy, ← Units.val_one, Units.val_inj] at he
  have h6 : A ^ (6 * k) = 1 := by
    calc A ^ (6 * k) = (-(A ^ 3)) ^ k * (-(A ^ 3)) ^ k := by
          rw [← mul_zpow, neg_mul_neg, ← pow_add, ← zpow_natCast A, ← zpow_mul]
          norm_num
      _ = 1 := by rw [he, one_mul]
  obtain rfl : k = 0 := by have := hA _ h6; omega
  simpa using hk

end Knot

end Canon

end
