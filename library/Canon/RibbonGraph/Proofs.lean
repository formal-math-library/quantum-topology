/-
The evaluation functor of Reshetikhin and Turaev on coloured ribbon diagrams over the square:
proof.
-/
import Canon.RibbonGraph.Statements
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Evaluation

/-!
# The evaluation functor on coloured ribbon diagrams over the square: proof

Let `V` be a linear ribbon category. The value of a coloured ribbon diagram over the square is
built from the value of framed tangles, which the universal property of the category of framed
tangles provides.

A diagram without coupons between centred objects is a framed tangle with coloured strings, and
has a value `RibbonGraphB.Diagram.freeVal`. A diagram without annular ribbons is cut: every
coupon gets a tail, a band that hangs from its bottom base down to the bottom face of the cube,
the ribbons attached to the coupon are led down the tail, and the colour of the coupon is put
in at the feet of the tail. The value `RibbonGraphB.Diagram.val` of the diagram is the value of
a cutting; it does not depend on the cutting. Annular ribbons are opened by marks, coupons
coloured by identities, and the value `RibbonGraphB.Diagram.presentedVal` of an arbitrary
diagram is the value of a diagram with marks from which it arises by erasing the marks.

This value is invariant under isotopy, multiplicative for stacking and for juxtaposition, and
has the values of the braiding, the twist, the duality and the coupons on the elementary
diagrams (`RibbonGraphB.isCentredEvaluation_presentedVal`). Its linear extension, after the
functor that moves the points of an object to the centre line of the square, is the evaluation
functor (`FurtherNotions.RibbonIsotopy.evaluation`).
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.RibbonIsotopy

universe w v u

namespace RibbonGraphB

/-- **The evaluation functor of Reshetikhin and Turaev on the ribbon diagrams over the square**
(Cooke, Proposition 1.8, after Turaev, Theorem I.2.5); proved.

Let `k` be a commutative ring and `V` a `k`-linear ribbon category: a braided monoidal category
with duals and a ribbon structure `θ`, whose tensor product of morphisms is `k`-bilinear. The
`V`-coloured ribbon diagrams over the square form a `k`-linear category under stacking. With the
tensor product of juxtaposition, the braiding of crossing ribbons, the duals of reversed
directions and the twist of twisted ribbons it is a ribbon category. Some `k`-linear functor `F`
from this category to `V` is braided monoidal and carries the twist of ribbon diagrams to `θ`, is
full and surjective on objects, sends every object with a single point of direction `+` to the
colour of the point, and sends to the colour of its coupon every elementary ribbon graph,
`RibbonGraphB.Diagram.IsElementaryGraph`, whose coupon has exactly one ribbon on each base, both
of direction `+`.

Route: the source gives no proof; it cites Turaev, Theorem I.2.5, which is proved there from a
presentation of the category of coloured ribbon graphs by generators and relations. No lemma
of this library is that presentation: the proof here departs from it and reduces the theorem
to framed tangles without coupons. (1) A class of framed tangles with coloured strings has a
value in `V`, `TangleB.FramedHom.cval`, since the classes of framed tangles are the morphisms
of the ribbon category presented by crossings, cups and caps, `TangleB.FT.classFunctor`. A
diagram without coupons between centred objects has a class `RibbonGraphB.Diagram.tangleClass`
and the value `RibbonGraphB.Diagram.freeVal`. (2) A diagram without annular ribbons is cut
along tails of its coupons down to the bottom face, and the value of a cutting,
`RibbonGraphB.Diagram.Cutting.val`, is the value of the cut diagram after the plugs
`RibbonGraphB.Diagram.plug` of the coupons. All cuttings have one value,
`RibbonGraphB.Diagram.Cutting.val_eq_val`, which is the value `RibbonGraphB.Diagram.val` of
the diagram: for cuttings with the coupons in the same order,
`RibbonGraphB.Diagram.Cutting.val_eq_of_order_eq`, one tail is moved at a time,
`RibbonGraphB.Diagram.Cutting.val_eq_of_update_rule`, and a ribbon that crosses the cable of
the moving tail does not change the value,
`RibbonGraphB.Diagram.TailSystem.Sweep.cutsSameVal_of_isEvent`; neighbours in the order are
exchanged by `RibbonGraphB.Diagram.Cutting.exists_swap`. (3) The value of a stack is the
composite of the values, `RibbonGraphB.Diagram.IsStack.val_eq`; the value of vertical ribbons
beside a diagram is the value of the diagram whiskered,
`RibbonGraphB.Diagram.IsTensor.val_eq_whiskerLeft`; erasing a mark, a coupon coloured by an
identity, does not change the value, `RibbonGraphB.Diagram.ErasesIn.val_eq`, since the two
ribbons of the mark are joined across its square,
`RibbonGraphB.Diagram.Cut.exists_cutting_val_eq`; and a planar diagram with one coupon has the
colour of the coupon as its value,
`RibbonGraphB.Diagram.IsSingleCoupon.arrow_val_eq_coupon_of_planar`, by
`RibbonGraphB.Diagram.IsMark.exists_joined`. (4) A diagram with annular ribbons is given the
value `RibbonGraphB.Diagram.presentedVal` of a diagram without annular ribbons from which it
arises by erasing marks, and this value is an evaluation of the diagrams between centred
objects, `RibbonGraphB.isCentredEvaluation_presentedVal`. (5) An evaluation gives the functor,
`FurtherNotions.RibbonIsotopy.evaluation`: the category of diagrams is a ribbon category,
`RibbonGraphB.RibbonCat.isRibbon_twistIso`, the points of an object are moved to the centre line,
`RibbonGraphB.RibbonCat.centringFunctor`, and the linear extension of the evaluation is a ribbon
functor, `FurtherNotions.RibbonIsotopy.isRibbonFunctor_evaluation`, and full,
`FurtherNotions.RibbonIsotopy.full_evaluation`. (6) An elementary ribbon graph with one ribbon on
each base of its coupon is such a planar diagram with one coupon,
`RibbonGraphB.Diagram.IsElementaryGraph.two_ribbons`, so its value is the colour of the coupon,
`FurtherNotions.RibbonIsotopy.arrow_evaluation_map`.
Departures: `V` is not assumed strict; the values on a single point and on a planar diagram
with one coupon are those of Turaev's theorem, which the source does not repeat. -/
theorem exists_full_ribbon_functor_eval_proved (k : Type w) [CommRing k] (V : Type u)
    [Category.{v} V] [MonoidalCategory V] [BraidedCategory V] [RightRigidCategory V]
    [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V)
    (hθ : TensorCat.IsRibbon θ) :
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
        Arrow.mk (F.map (D.hom k)) = Arrow.mk (D.colouring.coupon c) :=
  ⟨RibbonCat.isRibbon_twistIso k V, evaluation k hθ, braidedEvaluation k hθ, inferInstance,
    inferInstance, isRibbonFunctor_evaluation k hθ, full_evaluation k hθ,
    surjective_evaluation_obj k hθ,
    fun A _ hA ha => (evaluation_obj k hθ A).trans (Boundary.evalObj_of_pts_eq_singleton hA ha),
    fun _ _ _ _ _ _ hD hr hr' hb ht => arrow_evaluation_map k hθ hD hr hr' hb ht⟩

end RibbonGraphB
