/-
Tests for the isomorphism of functors of skein categories induced by an isotopy.
-/
import Canon.Lemmas.Links2.SkeinCategory.Track
import Canon.Published2.SkeinCategory.InducedIso

/-!
# Tests for the isomorphism induced by an isotopy

The components are the ribbon tangles traced out by the isotopy, and an isotopy that stands still
gives the identity.
-/

namespace Published2.SkeinCategory.InducedIsoSanity

open CategoryTheory MonoidalCategory RibbonGraphB Set TopologicalSpace
open scoped ContDiff Manifold

universe w v u

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [T2Space N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens M} {V : Opens N}

/-- Value. The component at an object is the ribbon tangle that the isotopy traces out on it. -/
theorem inducedIso_hom_app [T2Space M] (σ : ℝ → M → M)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : ℝ × M => σ z.1 z.2)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ U) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hinj₀ : Function.Injective (σ 0)) (hinj₁ : Function.Injective (σ 1))
    (hdet₀ : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 0) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hdet₁ : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 1) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    HEq ((inducedIso k θ σ hσ hU hinj hdet hinj₀ hinj₁ hdet₀ hdet₁).hom.app (SkeinCat.obj k θ X))
      (SkeinCat.traced k θ σ hσ hU hinj
        (fun t ht p hp => injective_of_det_pos (hdet t ht p hp)) X) := by
  have h (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (σ t) :=
    hσ.comp (contMDiff_const.prodMk contMDiff_id)
  refine (conj_eqToHom_iff_heq _ _ (SkeinCat.induced_obj k θ (σ 0) (h 0) hinj₀ hdet₀ _ X)
    (SkeinCat.induced_obj k θ (σ 1) (h 1) hinj₁ hdet₁ _ X)).1 ?_
  exact congrArg (fun f => CategoryStruct.comp _ (CategoryStruct.comp f _))
    (SkeinCat.homMk_eq_of_figure_eq k θ
      (SurfaceDiagram.figure_mapLevel_verticals ⟨hσ, hU, hinj, hdet⟩ X).symm)

/-- Value. An isotopy that stands still gives the identity. -/
theorem inducedIso_const (f : M → N) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : Function.Injective f)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    inducedIso k θ (C := C) (fun _ => f) (hf.comp contMDiff_snd) (fun _ _ => hV)
      (fun _ _ => hinj.injOn) (fun _ _ p _ => hdet p) hinj hinj hdet hdet = Iso.refl _ := by
  ext X
  have h : IsEmbeddingIsotopy (fun _ => f) U V :=
    ⟨hf.comp contMDiff_snd, fun _ _ => hV, fun _ _ => hinj.injOn, fun _ _ p _ => hdet p⟩
  have e : SkeinCat.homMk k θ (imageAlong (identityDiagram X.as.as) (fun _ => f)
      (hf.comp contMDiff_snd) (fun _ _ => hV) (fun _ _ => hinj.injOn) fun _ _ p _ => hdet p) =
        𝟙 _ :=
    SkeinCat.homMk_mapLevel_const_verticals k θ h (left_mem_Icc.2 zero_le_one) X.as.as
  refine (congrArg (fun g => CategoryStruct.comp _ (CategoryStruct.comp g _)) e).trans ?_
  have q := SkeinCat.induced_obj k θ f hf hinj hdet hV X.as.as
  exact (congrArg (CategoryStruct.comp _) (Category.id_comp _)).trans
    ((eqToHom_trans q q.symm).trans (eqToHom_refl _ _))

end Published2.SkeinCategory.InducedIsoSanity
