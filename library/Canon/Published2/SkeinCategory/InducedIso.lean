/-
The natural isomorphism of the functors of skein categories induced by isotopic embeddings, after
Cooke, Excision of skein categories and factorisation homology, Remark 1.18.
-/
import Canon.Lemmas.RibbonGraph.Surface.IsotopicEmbeddings
import Canon.Published2.SkeinCategory.IdentityDiagram
import Canon.Published2.SkeinCategory.ImageAlong

/-!
# Isotopic embeddings induce isomorphic functors of skein categories

An isotopy of embeddings of a surface `U` into a surface `V` traces out, on each object of the skein
category of `U`, a ribbon tangle from its image under the first embedding to its image under the
last. These tangles are natural and invertible, so the functors of skein categories that the two
embeddings induce are isomorphic.

## Main definitions

* `Published2.SkeinCategory.inducedIso`: the isomorphism of the induced functors.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace Published2.SkeinCategory

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [T2Space N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens M} {V : Opens N}

/-- The **isomorphism of functors of skein categories induced by an isotopy** `σ t`, `t ∈ [0, 1]`,
of orientation-preserving embeddings of the surface `U` in the surface `V`. It leads from the
functor of skein categories induced by `σ 0` to the functor induced by `σ 1`.

Its component at an object `X` is the ribbon tangle that the isotopy traces out on `X`, from the
image of `X` under `σ 0` to its image under `σ 1`: the image of the identity diagram of `X` under
the track of the isotopy.

See more: cooke-excision-skein-categories p.9
Convention: the isotopy is a smooth family of maps of the surfaces `M` and `N` for all real times, and only the times in `[0, 1]` enter; `σ 0` and `σ 1` are embeddings of all of `M`, as the induced functors ask. -/
def inducedIso (σ : ℝ → M → N)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : ℝ × M => σ z.1 z.2)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ V) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hinj₀ : Function.Injective (σ 0)) (hinj₁ : Function.Injective (σ 1))
    (hdet₀ : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 0) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hdet₁ : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 1) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    SkeinCat.induced k θ (C := C) (σ 0) (hV 0 (left_mem_Icc.2 zero_le_one)) hinj₀.injOn
        (fun p _ => hdet₀ p) ≅
      SkeinCat.induced k θ (σ 1) (hV 1 (right_mem_Icc.2 zero_le_one)) hinj₁.injOn
        fun p _ => hdet₁ p :=
  NatIso.ofComponents
    (fun X =>
      eqToIso (SkeinCat.induced_obj k θ (σ 0) (hσ.comp (contMDiff_const.prodMk contMDiff_id)) hinj₀
          hdet₀ _ X.as.as) ≪≫
        @asIso _ _ _ _ (SkeinCat.homMk k θ (imageAlong (identityDiagram X.as.as) σ hσ hV hinj hdet))
          (SkeinCat.trackIso k θ ⟨hσ, hV, hinj, hdet⟩ X.as.as).isIso_hom ≪≫
        eqToIso (SkeinCat.induced_obj k θ (σ 1) (hσ.comp (contMDiff_const.prodMk contMDiff_id))
          hinj₁ hdet₁ _ X.as.as).symm)
    fun f => (SkeinCat.inducedIsoOfIsotopy k θ ⟨hσ, hV, hinj, hdet⟩ hinj₀ hinj₁ hdet₀
      hdet₁).hom.naturality f

end Published2.SkeinCategory
