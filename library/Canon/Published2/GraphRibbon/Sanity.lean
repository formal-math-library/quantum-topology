/-
Tests for the ribbon category of coloured ribbon graphs.
-/
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Published2.GraphRibbon
import Canon.TensorCat.TangleCalculus

/-!
# Tests for the ribbon category of coloured ribbon graphs

The Reshetikhin–Turaev functor of every ribbon category carries the braiding, the twist and the
duals of the category of coloured ribbon graphs to those of the ribbon category.  The trace of a
ribbon graph is its closure.  An example with numbers tells the crossing from the opposite one and
the full turn from the opposite one, and shows that the category is not symmetric.
-/

namespace Published2.GraphRibbon.Sanity

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB

/-- The row of one end with the colour `V`, directed upwards for `b = true`. -/
def strand {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (V : C) (b : Bool) :
    GraphCat C :=
  FreeMonoidalCategory.of (V, b)

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The dual of two rows side by side consists of the duals in the opposite order, and the dual of
one strand is the strand with the opposite direction. -/
theorem rightDual_eq (X Y : GraphCat C) (V : C) (b : Bool) :
    (X ⊗ Y)ᘁ = Yᘁ ⊗ Xᘁ ∧ (strand V b)ᘁ = strand V !b := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- **The trace of a ribbon graph is its closure.** -/
theorem ribbonTrace_homMk {X : GraphCat C} (T : RibbonDiagramB C X X) :
    TensorCat.ribbonTrace (ribbonStructure (C := C)).twist (GraphCat.homMk T) =
      GraphCat.homMk T.closure :=
  (Row.mk_closure T).symm

variable [BraidedCategory C] (r : TensorCat.RibbonStructure C)

/-- The Reshetikhin–Turaev functor of a ribbon category carries the braiding of ribbon graphs to the
braiding. -/
theorem map_braiding (X Y : GraphCat C) : r.tangleCalculus.map (β_ X Y).hom =
    (β_ (r.tangleCalculus.obj X) (r.tangleCalculus.obj Y)).hom :=
  rfl

/-- The Reshetikhin–Turaev functor of a ribbon category carries the twist of ribbon graphs to the
twist. -/
theorem map_twist (X : GraphCat C) : r.tangleCalculus.map (ribbonStructure.twist.hom.app X) =
    r.twist.hom.app (r.tangleCalculus.obj X) :=
  rfl

/-- The Reshetikhin–Turaev functor of a ribbon category carries the duality of a strand to the
duality of its colour. -/
theorem map_unit_counit (V : C) :
    r.tangleCalculus.map (η_ (strand V true) (strand V true)ᘁ) = η_ V Vᘁ ∧
      r.tangleCalculus.map (ε_ (strand V true) (strand V true)ᘁ) = ε_ V Vᘁ :=
  ⟨rfl, rfl⟩

end General

section Example

open TensorCat TensorCat.Pointed ModifiedTrace.Example

/-- In the example the crossing of a strand of degree `1` with itself has the value `2`, its full
turn the value `3`, and the cup and the cap have the value `1`. -/
theorem scalar_values :
    let F := (⟨signTwist, isRibbon_signTwist⟩ : RibbonStructure (Pointed b45)).tangleCalculus
    let X : GraphCat (Pointed b45) := FreeMonoidalCategory.of (ob 1, true)
    scalar (F.map (β_ X X).hom) = 2 ∧ scalar (F.map (ribbonStructure.twist.hom.app X)) = 3 ∧
      scalar (F.map (η_ X Xᘁ)) = 1 ∧ scalar (F.map (ε_ X Xᘁ)) = 1 := by
  decide

/-- The category of coloured ribbon graphs is not symmetric: two strands that wind round each other
once are not two parallel strands. -/
theorem braiding_comp_braiding_ne_id : let X := strand (ob 1) true
    (β_ X X).hom ≫ (β_ X X).hom ≠ 𝟙 (X ⊗ X) :=
  fun h => absurd (congrArg (fun f => scalar ((⟨signTwist, isRibbon_signTwist⟩ :
    RibbonStructure (Pointed b45)).tangleCalculus.map f)) h) (by decide)

end Example

end Published2.GraphRibbon.Sanity
