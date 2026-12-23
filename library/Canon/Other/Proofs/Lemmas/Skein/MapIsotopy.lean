import Canon.Other.Proofs.Skein.SkeinModule.Map
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily

/-!
# Isotopic embeddings induce the same map of skein modules

A smooth family of injective immersions moves every framed link by an isotopy, so the maps of
skein modules induced by its two ends are equal.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- The images of a framed link under the two ends of a smooth family of injective immersions are
joined by an isotopy. -/
lemma FramedLink.isotopyStep_map_family (L : FramedLink I M) {g : ℝ → M → N}
    (hg : ContMDiff (𝓘(ℝ).prod I) J ∞ fun p : ℝ × M => g p.1 p.2)
    (hinj : ∀ s, Function.Injective (g s))
    (himm : ∀ s x, Function.Injective (mfderiv I J (g s) x))
    {f₀ f₁ : M → N} (h0 : g 0 = f₀) (h1 : g 1 = f₁)
    (hf₀ : ContMDiff I J ∞ f₀) (hf₁ : ContMDiff I J ∞ f₁)
    (hinj₀ : Function.Injective f₀) (hinj₁ : Function.Injective f₁)
    (himm₀ : ∀ x, Function.Injective (mfderiv I J f₀ x))
    (himm₁ : ∀ x, Function.Injective (mfderiv I J f₁ x)) :
    IsotopyStep (L.map hf₀ hinj₀ himm₀) (L.map hf₁ hinj₁ himm₁) := by
  subst h0 h1
  have hg' : ∀ s, ContMDiff I J ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨Equiv.refl _, fun _ => false,
    fun i p => tangentMap I J (g p.1) (L.band i p.2), fun i => ?_,
    fun s => L.isFramedLinkBand.map (hg' s) (hinj s) (himm s), fun _ _ => rfl,
    fun _ _ => rfl⟩
  exact (contMDiff_tangentMap_family hg).comp
    ((contDiff_fst.contMDiff).prodMk ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The maps of skein modules induced by the two ends of a smooth family of injective immersions
agree. -/
lemma SkeinModule.map_eq_of_family {g : ℝ → M → N}
    (hg : ContMDiff (𝓘(ℝ).prod I) J ∞ fun p : ℝ × M => g p.1 p.2)
    (hinj : ∀ s, Function.Injective (g s))
    (himm : ∀ s x, Function.Injective (mfderiv I J (g s) x))
    {f₀ f₁ : M → N} (h0 : g 0 = f₀) (h1 : g 1 = f₁)
    (hf₀ : ContMDiff I J ∞ f₀) (hf₁ : ContMDiff I J ∞ f₁)
    (hinj₀ : Function.Injective f₀) (hinj₁ : Function.Injective f₁)
    (ho₀ : IsOrientationPreserving o o' f₀) (ho₁ : IsOrientationPreserving o o' f₁) :
    SkeinModule.map R A hf₀ hinj₀ ho₀ = SkeinModule.map R A hf₁ hinj₁ ho₁ :=
  SkeinModule.hom_ext fun L => by
    rw [SkeinModule.map_mk, SkeinModule.map_mk]
    exact SkeinModule.mk_eq_mk_of_isIsotopic
      (.rel _ _ (L.isotopyStep_map_family hg hinj himm h0 h1 _ _ _ _ _ _))

end Canon
