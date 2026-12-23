import Canon.Published2.SkeinCategory.InducedUnion
import Canon.Published2.SkeinPoint

/-!
# Coloured points in disjoint planes

Planes in a surface without common points turn a family of objects of a ribbon category into an
object of the skein category of the surface, with one coloured point in each plane.

## Main definitions

* `Published2.SkeinCategory.pointsFunctor`: the functor on families of objects and morphisms.
-/

open CategoryTheory TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace Published2.SkeinCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (r : TensorCat.RibbonStructure C) {n : ℕ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] [T2Space N]

/-- The functor of **points and coupons in `n` planes** from families of `n` objects of the ribbon
category `C` to the skein category of the surface `V`. The orientation-preserving embeddings `f i`
send the plane into open parts `W i` of `V` without common points. A family of objects goes to one
point of each colour, with the point of colour `X i` in the image of `f i`, and a family of
morphisms to a ribbon with a coupon over each of these images.

See more: cooke-excision-skein-categories p.6
See more: cooke-excision-skein-categories p.10
Convention: the maps `f i` are smooth; for other maps the functor may be constant. -/
def pointsFunctor (f : Fin n → ℝ × ℝ → N) {V : Opens N} {W : Fin n → Opens N}
    (hW : ∀ i, W i ≤ V) (hdisj : Pairwise fun i j => Disjoint (W i : Set N) (W j))
    (hf : ∀ i p, f i p ∈ W i) (hinj : ∀ i, Function.Injective (f i))
    (hdet : ∀ i p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    (Fin n → C) ⥤ SkeinCat k r.twist V :=
  Functor.pi (fun _ => SkeinPoint.functor k r (U := ⊤) fun _ _ => trivial) ⋙
    inducedUnion k r.twist f hW hdisj (fun i p _ => hf i p) (fun i => (hinj i).injOn)
      fun i p _ => hdet i p

end Published2.SkeinCategory
