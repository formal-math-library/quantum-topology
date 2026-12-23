/-
The category of coloured ribbon tangles of Reshetikhin and Turaev, as the ribbon graphs without
coupons.
-/
import Canon.RibbonDiagram.GraphCat
import Mathlib.CategoryTheory.Monoidal.Widesubcategory

/-!
# The category of coloured ribbon tangles

Let `C` be a monoidal category with duals, in use the category of representations of a ribbon
Hopf algebra.  A `C`-coloured ribbon tangle is a `C`-coloured ribbon graph without coupons.  The
ribbon tangles between rows of signed colours, taken up to isotopy, are the morphisms of a
category: tangles are composed by stacking, and the tensor product puts rows and tangles side
by side.  It is the subcategory of the category of `C`-coloured ribbon graphs
`RibbonDiagramB.GraphCat C` with the same objects whose morphisms are the classes of the diagrams
without coupons.

## Main definitions

* `RibbonDiagramB.IsTangle T`: the diagram `T` has no coupon.
* `RibbonDiagramB.GraphCat.tangles C`: the morphisms of the category of ribbon graphs that are
  classes of diagrams without coupons.
* `RibbonDiagramB.TangleCat C`: the rows of signed colours, as the objects of the category of
  ribbon tangles.
* `RibbonDiagramB.TangleCat.monoidalCategory`: the category of `C`-coloured ribbon tangles with
  its tensor product.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram of a ribbon tangle: a diagram of a ribbon graph in which no coupon occurs. -/
def IsTangle : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → Prop
  | _, _, RibbonDiagramB.comp f g => IsTangle f ∧ IsTangle g
  | _, _, RibbonDiagramB.tensor f g => IsTangle f ∧ IsTangle g
  | _, _, RibbonDiagramB.coupon _ _ _ => False
  | _, _, _ => True

namespace GraphCat

variable (C) in
/-- The ribbon tangles among the morphisms of the category of `C`-coloured ribbon graphs: the
isotopy classes of the diagrams without coupons. -/
def tangles : MorphismProperty (GraphCat C) := fun X Y f =>
  ∃ T : RibbonDiagramB C X Y, T.IsTangle ∧ homMk T = f

/-- Parallel strands are a ribbon tangle. -/
theorem tangles_id (X : GraphCat C) : tangles C (𝟙 X) :=
  ⟨RibbonDiagramB.id X, trivial, rfl⟩

/-- A ribbon tangle stacked on a ribbon tangle is a ribbon tangle. -/
theorem tangles_comp {X Y Z : GraphCat C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : tangles C f)
    (hg : tangles C g) : tangles C (f ≫ g) := by
  obtain ⟨T, hT, rfl⟩ := hf
  obtain ⟨T', hT', rfl⟩ := hg
  exact ⟨T.comp T', ⟨hT, hT'⟩, rfl⟩

/-- Two ribbon tangles side by side are a ribbon tangle. -/
theorem tangles_tensorHom {X₁ Y₁ X₂ Y₂ : GraphCat C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : tangles C f) (hg : tangles C g) : tangles C (f ⊗ₘ g) := by
  obtain ⟨T, hT, rfl⟩ := hf
  obtain ⟨T', hT', rfl⟩ := hg
  exact ⟨T.tensor T', ⟨hT, hT'⟩, rfl⟩

/-- A rebracketing of a row is a ribbon tangle. -/
theorem tangles_rebracket {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    tangles C (rebracket s) :=
  ⟨RibbonDiagramB.struct s, trivial, rfl⟩

/-- The ribbon tangles contain the identities and are closed under composition. -/
instance tangles_isMultiplicative : (tangles C).IsMultiplicative where
  id_mem := tangles_id
  comp_mem _ _ := tangles_comp

/-- The ribbon tangles are closed under the tensor product and contain the rebracketings of
rows. -/
instance tangles_isMonoidalStable : (tangles C).IsMonoidalStable where
  whiskerLeft X _ _ _ hg := tangles_tensorHom (tangles_id X) hg
  whiskerRight _ hf Y := tangles_tensorHom hf (tangles_id Y)
  associator_hom_mem _ _ _ := tangles_rebracket _
  associator_inv_mem _ _ _ := tangles_rebracket _
  leftUnitor_hom_mem _ := tangles_rebracket _
  leftUnitor_inv_mem _ := tangles_rebracket _
  rightUnitor_hom_mem _ := tangles_rebracket _
  rightUnitor_inv_mem _ := tangles_rebracket _

end GraphCat

variable (C) in
/-- The objects of the category of `C`-coloured ribbon tangles: the rows of signed colours,
which are the objects of the category of `C`-coloured ribbon graphs. -/
def TangleCat : Type u :=
  WideSubcategory (GraphCat.tangles C)

namespace TangleCat

/-- The category of `C`-coloured ribbon tangles, without its tensor product: the subcategory of
the category of `C`-coloured ribbon graphs with the same objects whose morphisms are the ribbon
tangles. -/
instance category : Category.{max u v} (TangleCat C) :=
  inferInstanceAs (Category (WideSubcategory (GraphCat.tangles C)))

/-- The category of `C`-coloured ribbon tangles, with its tensor product.

Its objects are the finite rows of signed colours: sequences of ends of ribbons, each coloured
by an object of `C` and directed. A morphism from the row `X` to the row `Y` is an isotopy class
of `C`-coloured ribbon tangles whose ends below are those of `X` and whose ends above are those
of `Y`: a class of diagrams of ribbon graphs without coupons. The composite `f ≫ g` is the class
of a tangle of `g` put above a tangle of `f`, and the tensor product puts rows and tangles
beside each other, the second on the right of the first.

Convention: for any monoidal category `C` with right duals, the source's being the representations of a ribbon Hopf algebra; given as the subcategory of the category of ribbon graphs `RibbonDiagramB.GraphCat` on the classes of diagrams without coupons; rows are bracketed.
See more: standard textbooks
See more: bcgp-non-semisimple-tqft p.7 -/
instance monoidalCategory : MonoidalCategory (TangleCat C) :=
  inferInstanceAs (MonoidalCategory (WideSubcategory (GraphCat.tangles C)))

end TangleCat

end RibbonDiagramB
