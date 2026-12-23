/-
The graphical calculus of tangles of a ribbon category.
-/
import Canon.RibbonDiagram.GraphCat
import Canon.TensorCat.RibbonStructure
import Canon.Lemmas.RibbonDiagram.Eval

/-!
# The graphical calculus of tangles of a ribbon category

In a ribbon category `C` the morphisms that are built from braidings, evaluations and
coevaluations are drawn as diagrams of framed tangles whose strands are coloured by objects of
`C`: a strand stands for an identity, a crossing for a braiding, an arc for an evaluation or a
coevaluation and a box for a morphism; pieces side by side stand for the tensor product, and
pieces one after the other for the composite.  The drawing is coherent: the morphism depends
only on the tangle that is drawn, not on the way in which it is cut into pieces.  Behind this is
a functor from the category of coloured tangles to `C`, the functor of Reshetikhin and Turaev.

The category of coloured tangles, with boxes allowed, is `RibbonDiagramB.GraphCat C`, and a
ribbon category is a braided monoidal category with duals together with a
`TensorCat.RibbonStructure`.

## Main definitions

* `TensorCat.RibbonStructure.tangleCalculus r`: the functor from the category of `C`-coloured
  ribbon graphs to `C` that sends the class of a diagram to the morphism that the diagram
  depicts in the ribbon category given by `r`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The graphical calculus of tangles of the ribbon category given by the ribbon structure `r`
on the braided monoidal category with duals `C`: the functor `Φ` from the category of
`C`-coloured framed tangles, in which boxes marked by morphisms are allowed, to `C` that sends
a tangle to the morphism which its diagrams depict.

A row of ends of strands goes to the tensor product of its labels, an end at which a strand of
colour `X` runs in the direction in which the diagram is read being labelled `X`, and an end
at which it runs against that direction being labelled by the dual of `X`.  A diagram is an
expression in elementary pieces, and its morphism is found piece by piece: pieces side by side
give the tensor product, pieces one after the other the composite, and

* a box marked by a morphism `f` gives `f`;
* the positive crossing of the strands labelled `X` and `Y` gives the braiding
  `c : X ⊗ Y ⟶ Y ⊗ X`, and the negative crossing of the strands labelled `X` and `Y` gives
  `c⁻¹ : X ⊗ Y ⟶ Y ⊗ X`, the inverse of the braiding of `Y` and `X`;
* the arc of colour `X` from the row of the ends labelled `X` and its dual, in this order, to
  the empty row gives the evaluation `ev : X ⊗ Xᘁ ⟶ 𝟙`, and the arc from the empty row to the
  row of the ends labelled by the dual and `X` gives the coevaluation `coev : 𝟙 ⟶ Xᘁ ⊗ X`;
* the arcs with the labels of their ends in the other order give the evaluation
  `Xᘁ ⊗ X ⟶ 𝟙` and the coevaluation `𝟙 ⟶ X ⊗ Xᘁ` of the duality on the other side;
* a full twist of a strand gives the twist of `r`.

Diagrams of the same framed tangle give the same morphism, so that `Φ` is defined on tangles
up to framed isotopy; this is the coherence of the calculus.

See more: lyubashenko-invariants-mcg p.5
Convention: `X∨` is `Xᘁ`, in a ribbon category a dual of `X` on both sides; the arcs of (4), (5) are the arcs `cap X`, `cup X` (values `ε : Xᘁ ⊗ X ⟶ 𝟙`, `η`) turned by one twist and a crossing, and their values are the source's `ev = (θ ⊗ id) ≫ c ≫ ε : X ⊗ Xᘁ ⟶ 𝟙` and `coev = η ≫ c⁻¹ ≫ (id ⊗ θ⁻¹) : 𝟙 ⟶ Xᘁ ⊗ X`; a framed tangle is a morphism of `RibbonDiagramB.GraphCat C`: a diagram in elementary pieces, blackboard framed, up to the moves of `RibbonDiagramB.IsotopicB`; pictures (1)–(3) are elementary pieces, sent by `RibbonDiagramB.eval` to `f`, `c`, `c⁻¹`; the coupons are the boxes; an entry `(X, true)` of a row is an end labelled `X` and `(X, false)` an end labelled by `Xᘁ`, Mathlib's right dual, whose own evaluation `ε = ε_ X Xᘁ` and coevaluation `η = η_ X Xᘁ : 𝟙 ⟶ X ⊗ Xᘁ` are the values of `cap X` and `cup X`; `θ` is the twist of the ribbon structure and `c` the braiding; whether a picture is read downwards or upwards is not recorded. -/
def RibbonStructure.tangleCalculus (r : RibbonStructure C) : RibbonDiagramB.GraphCat C ⥤ C where
  obj X := RibbonDiagramB.obj X
  map {X Y} f :=
    Quotient.liftOn (s := RibbonDiagramB.GraphCat.isotopy X Y) f (RibbonDiagramB.eval r.twist)
      fun _ _ h => RibbonDiagramB.eval_eq_of_isotopic r.isRibbon h
  map_id _ := rfl
  map_comp f g := by
    obtain ⟨T, rfl⟩ := RibbonDiagramB.GraphCat.Hom.mk_surjective f
    obtain ⟨T', rfl⟩ := RibbonDiagramB.GraphCat.Hom.mk_surjective g
    rfl

end TensorCat
