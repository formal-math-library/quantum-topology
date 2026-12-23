import Canon.Tangle.FramedRibbon
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The universal property of the category of framed tangles: statement

The category of framed tangles is a ribbon category, and it is the universal one: a ribbon
category `C` with a chosen object `X` receives a braided monoidal functor from the category of
framed tangles that preserves the twist and sends the generating object, or its dual, to `X`,
and two such functors are isomorphic by exactly one monoidal natural isomorphism that is the
identity at that one-letter word (Etingof–Gelaki–Nikshych–Ostrik, Remark 8.10.3).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TangleB

/-- The category of framed tangles is the universal ribbon category.

The category `TangleB.FT` of framed tangles, with its braiding by crossings, its duality by cups
and caps and its twist `TangleB.FT.twist`, the straight ribbon with one full turn, is a ribbon
category. Let `C` be a ribbon category, that is, a braided monoidal category with duals and a
ribbon structure `θC`, and let `X` be an object of `C`. Take either one-letter word `[s]`: the
generating object `[false]`, a strand directed upwards, or its dual `[true]`. Then some braided
monoidal functor `F` from the category of framed tangles to `C` preserves the twist and sends
`[s]` to `X`. Moreover, whenever `F` and `G` are two such functors, exactly one monoidal natural
isomorphism from `F` to `G` has the identity of `X` as its component at `[s]`.

Catalogue: qt-prop-universal-property-of-the-category-of-framed-tangles
First proved or stated (we believe): Shum (1994), Tortile tensor categories. -/
theorem FT.isRibbon_twist_and_universal :
    TensorCat.IsRibbon FT.twist ∧
      ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
        (θC : 𝟭 C ≅ 𝟭 C), TensorCat.IsRibbon θC → ∀ (X : C) (s : Bool),
        (∃ (F : FT ⥤ C) (_ : F.Braided),
          TensorCat.IsRibbonFunctor F FT.twist θC ∧ F.obj ([s] : List Bool) = X) ∧
        ∀ (F G : FT ⥤ C) [F.Braided] [G.Braided]
          (hF : F.obj ([s] : List Bool) = X) (hG : G.obj ([s] : List Bool) = X),
          TensorCat.IsRibbonFunctor F FT.twist θC → TensorCat.IsRibbonFunctor G FT.twist θC →
          ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧
            α.hom.app ([s] : List Bool) = eqToHom (hF.trans hG.symm) := sorry

end TangleB
