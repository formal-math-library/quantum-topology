import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Diffeomorph
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwoBridgeAJ.KnotClassicalLimit
import Canon.Other.Proofs.Skein.LocalizedSkeinModule
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# The localised skein module under isotopy

A diffeomorphism of the sphere that preserves the orientation and takes a knot onto a second one
takes meridian extensions to meridian extensions. So the localised skein module of the second knot
is a quotient of that of the first, and finiteness passes along isotopy.

## Main results

* `Canon.Knot.exists_surjective_localizedSkeinModule`
* `Canon.Knot.localizedSkeinModule_finite_of_isIsotopicUnoriented`
* `Canon.Knot.localizedSkeinModule_finite_of_isIsotopic`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology TensorProduct
open LaurentPolynomial

-- Needed to find the module structures over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon.Knot

variable {K K' : Knot} {g : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- A diffeomorphism of the sphere that takes a knot onto another takes a smooth tube about the
first to one about the second. -/
theorem IsSmoothTube.diffeomorph_comp {f : Circle × ℂ → SphereThree} (hf : K.IsSmoothTube f)
    (hK : g '' K.1.sphereImage = K'.1.sphereImage) : K'.IsSmoothTube (g ∘ f) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨g.toHomeomorph.isOpenEmbedding.comp h1, g.contMDiff.comp h2, fun p => ?_, ?_⟩
  · rw [mfderiv_comp p (g.mdifferentiable (by simp) _) (h2.mdifferentiableAt (by simp))]
    exact (g.mfderivToContinuousLinearEquiv (by simp) (f p)).injective.comp (h3 p)
  · rw [show (fun z : Circle => (g ∘ f) (z, 0)) = g ∘ fun z => f (z, 0) from rfl, range_comp, h4,
      hK]

/-- An orientation-preserving diffeomorphism of the sphere that takes a knot onto another gives a
surjection of their localised skein modules. -/
theorem exists_surjective_localizedSkeinModule
    (hgo : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) g)
    (hK : g '' K.1.sphereImage = K'.1.sphereImage) :
    ∃ φ : K.LocalizedSkeinModule →ₗ[LocalizedMeridianRing] K'.LocalizedSkeinModule,
      Surjective φ := by
  have hmem : ∀ x : K.sphereComplement, g x ∈ K'.sphereComplement := fun x hx => by
    obtain ⟨y, hy, e⟩ := hK.ge hx
    exact x.2 (g.injective e ▸ hy)
  let h : K.sphereComplement → K'.sphereComplement := fun x => ⟨g x, hmem x⟩
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (g.contMDiff.comp contMDiff_subtype_val)
  have hi : Injective h := fun _ _ e => Subtype.ext (g.injective (congrArg Subtype.val e))
  have ho : IsOrientationPreserving K.complementOrientation K'.complementOrientation h :=
    IsOrientationPreserving.codRestrict (g.contMDiff.comp contMDiff_subtype_val)
      (fun x => PreservesOrientationAt.comp (hgo x)
        (ManifoldOrientation.isOrientationPreserving_restrict _ _ x)
        (g.mdifferentiable (by simp) _)
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))) _ _
  have hsurj : Surjective h := fun y =>
    ⟨⟨g.symm y, fun hy => y.2 (hK ▸ ⟨_, hy, g.apply_symm_apply y⟩)⟩,
      Subtype.ext (g.apply_symm_apply y)⟩
  have hext : ∀ {L U}, K.IsMeridianExtension L U →
      K'.IsMeridianExtension (L.map hs hi ho.injective_mfderiv)
        (U.map hs hi ho.injective_mfderiv) := by
    rintro L U ⟨f, hf, hL, μ, hU, hμ⟩
    refine ⟨g ∘ f, hf.diffeomorph_comp hK, ?_, μ.map hs hi ho.injective_mfderiv,
      hU.map hs hi ho.injective_mfderiv, ?_⟩
    · rw [FramedLink.image_map, image_image, range_comp,
        show (fun x => ((h x : K'.sphereComplement) : SphereThree)) = g ∘ Subtype.val from rfl,
        image_comp]
      exact (disjoint_image_iff g.injective).2 hL
    · rw [FramedLink.support_map, image_image]
      have e : ∀ v : TangentBundle (𝓡 3) K.sphereComplement,
          tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap (𝓡 3) (𝓡 3) h v) =
            tangentMap (𝓡 3) (𝓡 3) g (tangentMap (𝓡 3) (𝓡 3) Subtype.val v) := fun v =>
        (tangentMap_comp_at v (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
          (hs.mdifferentiableAt (by simp))).symm.trans
          (tangentMap_comp_at v (g.mdifferentiable (by simp) _)
            (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)))
      rw [image_congr fun v _ => e v, ← image_image, hμ, image_image]
      exact image_congr fun w _ => (tangentMap_comp_at (⟨w, w⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)
        (g.mdifferentiable (by simp) _)
        ((hf.2.1.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))).symm
  let S := SkeinModule.map ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit hs hi ho
  have hS : Surjective S := fun x => by
    induction x using SkeinModule.induction_on with
    | h0 => exact ⟨0, map_zero _⟩
    | hadd u v hu hv =>
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      exact ⟨a + b, map_add _ _ _⟩
    | hmk r L =>
      have : Nonempty K.sphereComplement := ⟨⟨_, K.1.northPole_notMem_sphereImage⟩⟩
      obtain ⟨L', hL'⟩ := FramedLink.exists_map_eq_of_image_subset hs hi
        (fun p => (ho p).bijective) L (by simp [hsurj.range_eq])
      exact ⟨r • SkeinModule.mk _ _ _ L', by rw [map_smul, SkeinModule.map_mk, hL']⟩
  let Φ := LinearMap.baseChange LocalizedMeridianRing S
  have hle : K.meridianRelations ≤ K'.meridianRelations.comap Φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨L, U, hLU, rfl⟩
    refine Submodule.subset_span ⟨_, _, hext hLU, ?_⟩
    rw [map_sub, map_smul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    simp only [S, SkeinModule.map_mk]
  refine ⟨Submodule.mapQ _ _ Φ hle, ?_⟩
  intro y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := LinearMap.lTensor_surjective _ hS y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- Finiteness of the localised skein module passes along isotopy, whatever the orientations. -/
theorem localizedSkeinModule_finite_of_isIsotopicUnoriented (h : K.1.IsIsotopicUnoriented K'.1)
    [Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule] :
    Module.Finite LocalizedMeridianRing K'.LocalizedSkeinModule := by
  obtain ⟨r, e, ψ, c, H⟩ := h
  obtain ⟨g, hgo, hg⟩ := ψ.exists_preserving_sphereDiffeomorph
    (K.1.reverseComponents r).isCompact_image
  have hK : g '' K.1.sphereImage = K'.1.sphereImage := by
    rw [← Link.sphereImage_reverseComponents K.1 r, Link.sphereImage, Link.sphereImage,
      ← Link.image_eq_of_isotopy e ψ c H, image_image, image_image]
    exact image_congr hg
  obtain ⟨φ, hφ⟩ := exists_surjective_localizedSkeinModule hgo hK
  exact Module.Finite.of_surjective φ hφ

/-- Finiteness of the localised skein module passes along isotopy. -/
theorem localizedSkeinModule_finite_of_isIsotopic (h : K.1.IsIsotopic K'.1)
    [Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule] :
    Module.Finite LocalizedMeridianRing K'.LocalizedSkeinModule :=
  localizedSkeinModule_finite_of_isIsotopicUnoriented h.isIsotopicUnoriented

end Canon.Knot

end
