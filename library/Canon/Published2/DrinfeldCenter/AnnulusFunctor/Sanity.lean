import Canon.Lemmas.Links2.DrinfeldCenter.AnnulusFusion
import Canon.Published2.DrinfeldCenter.AnnulusFunctor

/-!
# Tests for the functor from the string nets on the annulus to the Drinfeld centre
-/

namespace Published2.DrinfeldCenter.AnnulusFunctorTest

universe w v u

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter (forget)

section Pivotal

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [(forget C).IsRightAdjoint]

/-- One point of colour `V` on the circle goes to the induction of `V`. -/
theorem nonempty_iso_singleton (V : C) :
    Nonempty ((annulusFunctor k C).obj (CutNetCat.obj k [V]) ≅ (induction C).obj V) :=
  ⟨(induction C).mapIso (ρ_ V)⟩

/-- The empty family of points goes to the induction of the unit object. -/
theorem nonempty_iso_nil :
    Nonempty ((annulusFunctor k C).obj (CutNetCat.obj k []) ≅ (induction C).obj (𝟙_ C)) :=
  ⟨Iso.refl _⟩

/-- The functor is additive. -/
theorem map_add {L L' : CutNetCat k C} (a b : L ⟶ L') :
    (annulusFunctor k C).map (a + b) =
      (annulusFunctor k C).map a + (annulusFunctor k C).map b := by
  refine (congrArg (inductionHomEquiv k _ _).symm (congrArg (fun t => t ((inductionUnit C).app _))
    ((netAction k _ _ _).map_add a b))).trans ?_
  exact (inductionHomEquiv k _ _).symm.map_add _ _

/-- The functor is linear. -/
theorem map_smul {L L' : CutNetCat k C} (c : k) (a : L ⟶ L') :
    (annulusFunctor k C).map (c • a) = c • (annulusFunctor k C).map a := by
  refine (congrArg (inductionHomEquiv k _ _).symm (congrArg (fun t => t ((inductionUnit C).app _))
    ((netAction k _ _ _).map_smul c a))).trans ?_
  exact (inductionHomEquiv k _ _).symm.map_smul _ _

/-- A morphism `f : V ⟶ W` of `C`, drawn along a radius, goes to its induction. -/
theorem map_radial (L L' : List C)
    (f : Autonomous.listObj (fun X : C => X) L ⟶ Autonomous.listObj (fun X : C => X) L') :
    (annulusFunctor k C).map (X := CutNetCat.obj k L) (Y := CutNetCat.obj k L')
        (Tube.mk k (𝟙_ C) ((λ_ _).hom ≫ f ≫ (ρ_ _).inv)) = (induction C).map f :=
  inducedByNet_radial k f

/-- The loop of colour `X` around the annulus acts on the morphism from the induction of the unit
object to the unit object of the centre as the dimension of `X`. -/
theorem map_loop (X : C) :
    (inductionUnit C).app (𝟙_ C) ≫ (forget C).map ((annulusFunctor k C).map
      (X := CutNetCat.obj k []) (Y := CutNetCat.obj k []) (Tube.mk k X ((ρ_ X).hom ≫ (λ_ X).inv)) ≫
        (inductionHomEquiv k (𝟙_ C) (𝟙_ (DrinfeldCenter C))).symm (𝟙 (𝟙_ C))) =
      PivotalCategoryB.dim X :=
  unit_comp_inducedByNet_loop k X

end Pivotal

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- For a spherical fusion category `C` the functor exists on the category `TubeCat k C` of the
string nets on the annulus, and it is fully faithful: every morphism of the centre between two
inductions comes from exactly one net. -/
theorem full_and_faithful [(forget C).IsRightAdjoint] :
    (show TubeCat k C ⥤ DrinfeldCenter C from annulusFunctor k C).Full ∧
      (show TubeCat k C ⥤ DrinfeldCenter C from annulusFunctor k C).Faithful :=
  ⟨⟨fun {_ _} => (inducedByNet_bijective k _ _).2⟩, ⟨fun {_ _} _ _ h =>
    (inducedByNet_bijective k _ _).1 h⟩⟩

end Fusion

end Published2.DrinfeldCenter.AnnulusFunctorTest
