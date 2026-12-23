import Canon.CategoryTheory.Limits.Shapes.Universal
import Mathlib.CategoryTheory.Limits.Types.Coproducts

universe u

open CategoryTheory Limits

namespace QT.Witnesses.CategoryTheory.Limits.Shapes.Universal

/-- The category of types with its standard co-cartesian structure: the empty type `PEmpty` as
the chosen initial object and the disjoint union `X ⊕ Y` (injections `Sum.inl`, `Sum.inr`,
copairing by cases) as the chosen coproduct of `X` and `Y`. This is the notion
`qt-def-categorical-coproduct` (disjoint union in `Set`, with the empty set initial). -/
noncomputable def typesChosenFiniteCoproducts : ChosenFiniteCoproducts (Type u) where
  initial := ⟨_, Types.isInitialPEmpty⟩
  coprod := Types.binaryCoproductColimitCocone

/-- The chosen initial object is the empty type. -/
theorem typesChosenFiniteCoproducts_initial_pt :
    typesChosenFiniteCoproducts.{u}.initial.cocone.pt = PEmpty :=
  rfl

/-- The chosen coproduct of `X` and `Y` is the disjoint union `X ⊕ Y`. -/
theorem typesChosenFiniteCoproducts_coprod_pt (X Y : Type u) :
    (typesChosenFiniteCoproducts.coprod X Y).cocone.pt = (X ⊕ Y) :=
  rfl

end QT.Witnesses.CategoryTheory.Limits.Shapes.Universal

