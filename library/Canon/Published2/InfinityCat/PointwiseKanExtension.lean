import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityFoundations.KanExtension

/-!
# Left Kan extensions at one object

A functor on an `∞`-category `C` is a left Kan extension of its restriction to a full subcategory
when its value at every object `x` is the colimit over the objects of the subcategory over `x`. Here
this is asked at one object `x`.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial

namespace Published2.PointwiseKanExtension

variable {C E : SSet.{u}}

/-- The functor `G : C ⟶ E` is a **left Kan extension at `x`** of its restriction to the full
subcategory `C⁰` of `C` on a set `P` of objects: it sends the tautological cone on `C⁰_{/x}`, with
vertex `x`, to a colimit cocone. So `G x` is the colimit of `G` over `C⁰_{/x}`.

See more: lurie-htt p.289 ; lurie-htt p.290
Convention: the absolute notion, over a point; a cocone is a map out of the product with the interval. -/
def IsLeftKanExtendedAt (P : Set (C _⦋0⦌)) (G : C ⟶ E) (x : C _⦋0⦌) : Prop :=
  InfinityCat.IsColimitCocone
    ((pullback.snd (InfinityCat.fullSubcomplex C P).ι (Export.sliceOverVertexForget x) ▷ Δ[1]) ≫
      InfinityFoundations.sliceOverCone x ≫ G) (G.app _ x)

end Published2.PointwiseKanExtension
