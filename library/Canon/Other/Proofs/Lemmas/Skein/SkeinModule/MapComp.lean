import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Maps of skein modules along composites

The map of skein modules induced by a composite of embeddings is the composite of the maps.

## Main results

* `Canon.SkeinModule.map_map_apply`
-/

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace Canon.SkeinModule

variable {R : Type*} [CommRing R] {A : Rˣ}
  {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace H'' P] [IsManifold K ∞ P]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {o'' : ManifoldOrientation K P}

/-- The map of a composite is the composite of the maps. -/
lemma map_map_apply {f : M → N} {g : N → P} {k : M → P} (hk : k = g ∘ f) (hf : ContMDiff I J ∞ f)
    (hfi : Injective f) (hfo : IsOrientationPreserving o o' f) (hg : ContMDiff J K ∞ g)
    (hgi : Injective g) (hgo : IsOrientationPreserving o' o'' g) (hks : ContMDiff I K ∞ k)
    (hki : Injective k) (hko : IsOrientationPreserving o o'' k) (x : SkeinModule o R A) :
    map R A hg hgi hgo (map R A hf hfi hfo x) = map R A hks hki hko x := by
  subst hk
  refine LinearMap.congr_fun (hom_ext (g := (map R A hg hgi hgo).comp (map R A hf hfi hfo))
    (h := map R A hks hki hko) fun L => ?_) x
  rw [LinearMap.comp_apply, map_mk, map_mk, map_mk]
  refine mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  simp only [FramedLink.support_map, image_image]
  exact image_congr fun v _ => (tangentMap_comp_at v (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))).symm

end Canon.SkeinModule

end
