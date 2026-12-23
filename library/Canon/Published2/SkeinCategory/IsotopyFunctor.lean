import Canon.Published2.SkeinCategory.FramedMotion
import Canon.Published2.SkeinCategory.PointsFunctor
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Isotopies of planes and coloured points

Disjoint planes in a surface turn objects of a ribbon category into coloured points of the surface.
When the planes move, these points trace out ribbon tangles. Both together are a functor on the
fundamental groupoid of the space of embeddings of the planes.

## Main definitions

* `Published2.SkeinCategory.IsIsotopyFunctor`: a functor sends embeddings of planes to functors of
  coloured points, and isotopies to the tangles that the points trace out.
-/

open CategoryTheory TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe w v u

namespace Published2.SkeinCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (r : TensorCat.RibbonStructure C) {n : ℕ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] [T2Space N] {E : Type*} [TopologicalSpace E]

/-- Let `E` be a space of embeddings of `n` planes in the surface `V`: for each point `e` of `E`
there are orientation-preserving embeddings `f e i` of the plane in open parts `W e i` of `V`
without common points. The functor `F` from the fundamental groupoid of `E` to the functors of `n`
variables from the ribbon category `C` to the skein category of `V` is the **functor of points and
isotopies** when the following holds.

* At `e` it is the functor of points and coupons in the `n` planes: a family of objects goes to one
  point of each colour, the centre of its plane.
* A path in `E` moves the planes and so the `n` framed points. When they form a framed braid, the
  class of the path acts on a family of objects by the ribbon tangle of this braid.

For the space of all these embeddings, with the smooth compact-open topology, this is what the skein
category does with isotopies of embeddings of discs.

See more: cooke-excision-skein-categories p.31
See more: cooke-excision-skein-categories p.9 -/
structure IsIsotopyFunctor (f : E → Fin n → ℝ × ℝ → N) {V : Opens N} {W : E → Fin n → Opens N}
    (hW : ∀ e i, W e i ≤ V) (hdisj : ∀ e, Pairwise fun i j => Disjoint (W e i : Set N) (W e j))
    (hf : ∀ e i p, f e i p ∈ W e i) (hinj : ∀ e i, Function.Injective (f e i))
    (hdet : ∀ e i p,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f e i) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (F : FundamentalGroupoid E ⥤ (Fin n → C) ⥤ SkeinCat k r.twist V) : Prop where
  obj_eq (e : E) : F.obj ⟨e⟩ = pointsFunctor k r (f e) (hW e) (hdisj e) (hf e) (hinj e) (hdet e)
  map_eq {a b : E} (γ : Path a b) (β : FramedMotion V n)
    (h : ∀ i (t : unitInterval), β.point i t =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f (γ t) i) ⟨(1 / 2, 1 / 2), ((1, 0) : ℝ × ℝ)⟩)
    (X : Fin n → C) : Arrow.mk ((F.map (Path.Homotopic.Quotient.mk γ)).app X) =
      Arrow.mk (β.tangle X (fun _ => true) k r.twist)

end Published2.SkeinCategory
