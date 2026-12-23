import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# Restriction and composition of mapping spaces commute

Restricting maps of diagrams along a map of their sources commutes with composing them with a
map of their targets.
-/

open CategoryTheory

universe u

namespace TangleGeneral

open Canon.mapSpace (precomp postcomp)

variable {J : Type} [SmallCategory J]

/-- Restriction along a map of the sources commutes with composition with one of the targets. -/
theorem mapSpace_precomp_postcomp {X X' Y Y' : J ⥤ SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    precomp f Y ≫ postcomp X g = postcomp X' g ≫ precomp f Y' :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    Category.assoc (Functor.whiskerRight f _) φ g

end TangleGeneral
