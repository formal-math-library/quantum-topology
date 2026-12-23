import Canon.FurtherNotions.RibbonSquare.Ribbon
import Canon.RibbonGraph.ElementaryGraph
import Canon.RibbonGraph.Hom
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The evaluation functor on coloured ribbon diagrams over the square: statement

For a linear ribbon category `V`, the coloured ribbon diagrams over the square form a linear
ribbon category, and the evaluation of diagrams is a full linear ribbon functor from it to `V`
which is surjective on objects (Cooke, Proposition 1.8, after Turaev, Theorem I.2.5).
-/

open CategoryTheory MonoidalCategory Set

universe w v u

namespace RibbonGraphB

/-- The evaluation functor of Reshetikhin and Turaev on the ribbon diagrams over the square.

Let `k` be a commutative ring and `V` a `k`-linear ribbon category: a braided monoidal category
with duals and a ribbon structure `θ`, whose tensor product of morphisms is `k`-bilinear. The
`V`-coloured ribbon diagrams over the square form a `k`-linear category under stacking. With the
tensor product of juxtaposition, which is `k`-bilinear, the braiding of crossing ribbons, the
duals of reversed directions and the twist of twisted ribbons
(`FurtherNotions.RibbonSquare.monoidalCategory`, `FurtherNotions.RibbonSquare.braidedCategory`,
`FurtherNotions.RibbonSquare.rightRigidCategory`, `FurtherNotions.RibbonSquare.twist`) it is a ribbon
category, and some `k`-linear functor `F` from it to `V` has the following properties.

* It is a ribbon functor: it is braided monoidal and carries the twist of ribbon diagrams to `θ`.
* It is full, and it is surjective on objects.
* It sends every object with a single point, of direction `+`, to the colour of the point.
* It sends to the colour of the coupon, as an arrow of `V`, every elementary ribbon graph
  (`RibbonGraphB.Diagram.IsElementaryGraph`) whose coupon has exactly one ribbon on each base,
  both of direction `+`: the ribbon on the bottom base is attached by its top base and the
  ribbon on the top base by its bottom base.

Catalogue: qt-prop-ribbon-category-evaluation-functor-reshetikhin-turaev-functo
First proved or stated (we believe): Reshetikhin–Turaev (1990), Ribbon graphs and their invariants derived from quantum groups; Turaev (1992), Modular categories and 3-manifold invariants. -/
theorem exists_full_ribbon_functor_eval (k : Type w) [CommRing k] (V : Type u) [Category.{v} V]
    [MonoidalCategory V] [BraidedCategory V] [RightRigidCategory V] [Preadditive V] [Linear k V]
    [MonoidalPreadditive V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V) (hθ : TensorCat.IsRibbon θ) :
    TensorCat.IsRibbon (FurtherNotions.RibbonSquare.twist k V) ∧
    ∃ (F : RibbonCat k V ⥤ V) (_ : F.Braided) (_ : F.Additive), F.Linear k ∧
      TensorCat.IsRibbonFunctor F (FurtherNotions.RibbonSquare.twist k V) θ ∧ F.Full ∧
      Function.Surjective F.obj ∧
      (∀ (A : RibbonCat k V) (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool),
        Boundary.pts A = {a} → a.2.2.2 = true → F.obj A = a.2.2.1) ∧
      ∀ (A B : RibbonCat k V) (D : Diagram A B) (c : Fin D.graph.coupons)
        (r r' : Fin D.graph.ribbons), D.IsElementaryGraph c →
        D.graph.dir r = true → D.graph.dir r' = true →
        D.graph.legs c false = [(r, true)] → D.graph.legs c true = [(r', false)] →
        Arrow.mk (F.map (D.hom k)) = Arrow.mk (D.colouring.coupon c) := sorry

end RibbonGraphB
