import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Family
import Canon.RibbonGraph.Surface.Induced

/-!
# Skein categories and embeddings of disjoint unions

An embedding of the disjoint union of finitely many surfaces in a surface induces a functor of
several variables between the skein categories. For planes in a surface these functors are the
structure maps of the algebra over discs that the skein category of the plane is.

## Main definitions

* `Published2.SkeinCategory.inducedUnion`: the functor of several variables.
-/

open CategoryTheory TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace Published2.SkeinCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {n : ℕ} {M : Fin n → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (ℝ × ℝ) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (M i)] [∀ i, IsOrientedAtlas (M i)]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] [T2Space N]

/-- The functor of `n` variables from the skein categories of the surfaces `U i` to the skein
category of the surface `V` that is **induced by an embedding of their disjoint union**: the
orientation-preserving embeddings `f i` send the surfaces `U i` into open parts `W i` of `V` without
common points, and the functor takes the images of objects and of morphisms and puts them beside
each other in `V`.

See more: cooke-excision-skein-categories p.10
Convention: the maps `f i` are smooth and injective on all of `M i`; for other maps the functor may be constant. -/
def inducedUnion (f : ∀ i, M i → N) {U : ∀ i, Opens (M i)} {V : Opens N} {W : Fin n → Opens N}
    (hW : ∀ i, W i ≤ V) (hdisj : Pairwise fun i j => Disjoint (W i : Set N) (W j))
    (hf : ∀ i, ∀ p ∈ U i, f i p ∈ W i) (hinj : ∀ i, Set.InjOn (f i) (U i))
    (hdet : ∀ i, ∀ p ∈ U i,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    (∀ i, SkeinCat k θ (U i)) ⥤ SkeinCat k θ V :=
  Functor.pi (fun i => SkeinCat.induced k θ (f i) (hf i) (hinj i) (hdet i)) ⋙
    SkeinCat.juxtaposeFamily k θ hW hdisj

end Published2.SkeinCategory
