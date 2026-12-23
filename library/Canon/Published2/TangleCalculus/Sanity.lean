/-
Tests for the Reshetikhin–Turaev functor as a braided monoidal functor.
-/
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Published2.TangleCalculus

/-!
# Tests for the Reshetikhin–Turaev functor as a braided monoidal functor

* The functor is a ribbon functor: it also carries the twist to the twist.
* It is full and surjective on objects, and the value of two ribbon graphs side by side is the tensor
  product of their values, without any correction.
* Through the comparison isomorphisms a coupon goes to the morphism that marks it, a cap to the
  evaluation, a cup to the coevaluation and a crossing to the braiding.
* The twists of the rows give another monoidal structure on the same functor, with the double
  braidings as comparison isomorphisms.
-/

namespace Published2.TangleCalculus.Sanity

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB Functor.LaxMonoidal

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (r : TensorCat.RibbonStructure C)

/-- **The Reshetikhin–Turaev functor is a ribbon functor.** -/
theorem isRibbonFunctor :
    TensorCat.IsRibbonFunctor r.tangleCalculus GraphRibbon.ribbonStructure.twist r.twist :=
  ⟨GraphRibbon.ribbonStructure.isRibbon, r.isRibbon, fun _ => rfl⟩

/-- Every morphism between the objects of two rows is the value of a ribbon graph, namely of a
single coupon. -/
theorem full : r.tangleCalculus.Full where
  map_surjective {X Y} f := ⟨GraphCat.homMk (RibbonDiagramB.coupon X Y f), rfl⟩

/-- Every object is the object of a row. -/
theorem surjective_obj : Function.Surjective r.tangleCalculus.obj := fun V =>
  ⟨FreeMonoidalCategory.of (V, true), rfl⟩

/-- The functor is strict: a ribbon graph beside another one has the tensor product of the two
values as value. -/
theorem map_tensorHom {X Y X' Y' : GraphCat C} (f : X ⟶ Y) (f' : X' ⟶ Y') :
    r.tangleCalculus.map (f ⊗ₘ f') = r.tangleCalculus.map f ⊗ₘ r.tangleCalculus.map f' := by
  have h := μ_natural r.tangleCalculus f f'
  exact (Category.id_comp _).symm.trans (h.symm.trans (Category.comp_id _))

/-- A coupon with two strands below goes to the morphism that marks it. -/
theorem μ_comp_map_coupon {X Y Z : C} (f : X ⊗ Y ⟶ Z) :
    μ r.tangleCalculus (FreeMonoidalCategory.of (X, true)) (FreeMonoidalCategory.of (Y, true)) ≫
      r.tangleCalculus.map (GraphCat.homMk (RibbonDiagramB.coupon
        ((FreeMonoidalCategory.of (X, true)).tensor (FreeMonoidalCategory.of (Y, true)))
        (FreeMonoidalCategory.of (Z, true)) f)) = f :=
  Category.id_comp f

/-- A cap goes to the evaluation. -/
theorem μ_comp_map_cap (X : C) :
    μ r.tangleCalculus (FreeMonoidalCategory.of (X, false)) (FreeMonoidalCategory.of (X, true)) ≫
      r.tangleCalculus.map (GraphCat.homMk (RibbonDiagramB.cap X)) =
        ε_ X Xᘁ ≫ ε r.tangleCalculus :=
  (Category.id_comp _).trans (Category.comp_id _).symm

/-- A cup goes to the coevaluation. -/
theorem ε_comp_map_cup (X : C) :
    ε r.tangleCalculus ≫ r.tangleCalculus.map (GraphCat.homMk (RibbonDiagramB.cup X)) =
      η_ X Xᘁ ≫ μ r.tangleCalculus (FreeMonoidalCategory.of (X, true))
        (FreeMonoidalCategory.of (X, false)) :=
  (Category.id_comp _).trans (Category.comp_id _).symm

/-- The positive crossing of two rows goes to the braiding. -/
theorem μ_comp_map_crossing (X Y : GraphCat C) :
    μ r.tangleCalculus X Y ≫ r.tangleCalculus.map (GraphCat.homMk (RibbonDiagramB.crossing X Y)) =
      (β_ (r.tangleCalculus.obj X) (r.tangleCalculus.obj Y)).hom ≫ μ r.tangleCalculus Y X :=
  (Category.id_comp _).trans (Category.comp_id _).symm

end General

section Example

open TensorCat TensorCat.Pointed ModifiedTrace.Example

/-- In the example the comparison isomorphism of two strands of degree `1` is the number `1`. -/
theorem scalar_comparison :
    let F := (⟨signTwist, isRibbon_signTwist⟩ : RibbonStructure (Pointed b45)).tangleCalculus
    let X : GraphCat (Pointed b45) := FreeMonoidalCategory.of (ob 1, true)
    scalar (μ F X X) = 1 ∧ scalar (ε F) = 1 := by
  decide

/-- The twists of the rows make another monoidal structure on the same functor, in which two rows are
joined by the double braiding. -/
theorem ne_transport :
    let r : RibbonStructure (Pointed b45) := ⟨signTwist, isRibbon_signTwist⟩
    (braided r).toMonoidal ≠
      @Functor.Monoidal.transport _ _ _ _ _ _ r.tangleCalculus r.tangleCalculus
        (braided r).toMonoidal (Functor.isoWhiskerLeft r.tangleCalculus r.twist) := by
  intro r h
  have h' := congrArg (fun S : r.tangleCalculus.Monoidal =>
    scalar (@μ _ _ _ _ _ _ r.tangleCalculus S.toLaxMonoidal
      (FreeMonoidalCategory.of (ob 1, false)) (FreeMonoidalCategory.of (ob 1, true)))) h
  revert h'
  decide

end Example

end Published2.TangleCalculus.Sanity
