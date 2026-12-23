/-
Tests of the grading shift of p-DG modules.
-/
import Canon.Published3.PDG.GradingShift
import Canon.Lemmas.Links3.PDG.PointShift
import Canon.Lemmas.PDG.Derived.SuspensionSquare

/-!
# Tests for the grading shift

* The shift of a p-DG module is the module with the shifted grading, and the isomorphisms of the
  action are the identity on elements.
* The shifts of the homotopy category and of the derived category are those of the modules.
* On the derived category the suspension, done twice, is the shift by `-pδ`.
* Over the field with two elements, the field in degree zero is not isomorphic to a shift of itself
  in the derived category.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

attribute [local instance] gradingShift homotopyGradingShift derivedGradingShift

/-- The shift of a p-DG module by `t` is the module `M{t}`. -/
theorem shiftFunctor_obj (M : Mod A) (t : ℤ) : (shiftFunctor (Mod A) t).obj M = M.shift t :=
  rfl

/-- The shift of a morphism has the same values. -/
theorem shiftFunctor_map {M N : Mod A} (f : M ⟶ N) (t : ℤ) (m : M.carrier) :
    Mod.Hom.toLinearMap ((shiftFunctor (Mod A) t).map f) m = f.toLinearMap m :=
  rfl

/-- The isomorphism of `M{0}` with `M` is the identity on elements. -/
theorem shiftFunctorZero_app (M : Mod A) (m : M.carrier) :
    Mod.Hom.toLinearMap ((shiftFunctorZero (Mod A) ℤ).hom.app M) m = m :=
  rfl

/-- The isomorphism of `M{s + t}` with `M{s}{t}` is the identity on elements. -/
theorem shiftFunctorAdd_app (M : Mod A) (s t : ℤ) (m : M.carrier) :
    Mod.Hom.toLinearMap ((shiftFunctorAdd (Mod A) s t).hom.app M) m = m :=
  rfl

/-- In the homotopy category, the shift by `t` of the class of a morphism is the class of its
shift. -/
theorem homotopy_shiftFunctor_map {M N : Mod A} (f : M ⟶ N) (t : ℤ) :
    (shiftFunctor (HomotopyCategory A) t).map ((toHomotopy A).map f) =
      (toHomotopy A).map ((shiftFunctor (Mod A) t).map f) :=
  rfl

/-- The class of a shifted p-DG module is the shift of its class. -/
theorem homotopy_shiftFunctor_obj (M : Mod A) (t : ℤ) :
    (shiftFunctor (HomotopyCategory A) t).obj ((toHomotopy A).obj M) =
      (toHomotopy A).obj (M.shift t) :=
  rfl

/-- In the derived category, a shifted p-DG module is the shift of the p-DG module. -/
theorem nonempty_shift_toDerived_iso (M : Mod A) (t : ℤ) :
    Nonempty ((shiftFunctor (DerivedCategory A) t).obj (toDerived M) ≅ toDerived (M.shift t)) :=
  ⟨derivedShiftIso M t⟩

/-- The shift is the only functor on the derived category that shifts the p-DG modules, naturally:
any other one is isomorphic to it. -/
theorem nonempty_iso_shiftFunctor (t : ℤ) (G : DerivedCategory A ⥤ DerivedCategory A)
    (e : toHomotopy A ⋙ derivedQ A ⋙ G ≅ shiftFunctor (Mod A) t ⋙ toHomotopy A ⋙ derivedQ A) :
    Nonempty (G ≅ shiftFunctor (DerivedCategory A) t) := by
  have := Localization.full_whiskeringLeft (derivedQ A) (quasiIso A) (DerivedCategory A)
  have := Localization.faithful_whiskeringLeft (derivedQ A) (quasiIso A) (DerivedCategory A)
  have e' : derivedQ A ⋙ G ≅ homotopyShift A t ⋙ derivedQ A :=
    ((Functor.whiskeringLeft (Mod A) _ _).obj (toHomotopy A)).preimageIso e
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (derivedQ A)).preimageIso
    (e' ≪≫ (Localization.Lifting.iso (derivedQ A) (quasiIso A) (homotopyShift A t ⋙ derivedQ A)
      (derivedShift A t)).symm)⟩

/-- Two suspensions are the shift by `-pδ`. -/
theorem nonempty_suspension_suspension_iso [Fact p.Prime] [CharP k p] (A : Alg k p δ) :
    Nonempty (DerivedCategory.suspension A ⋙ DerivedCategory.suspension A ≅
      shiftFunctor (DerivedCategory A) (-((p : ℤ) * δ))) :=
  ⟨suspensionSquareIso A⟩

/-- Over the field with two elements, the field in degree zero is not isomorphic in the derived
category to its shift by one. -/
theorem isEmpty_point_iso : IsEmpty ((shiftFunctor (DerivedCategory FieldTwo.base) (1 : ℤ)).obj
    (toDerived FieldTwo.point) ≅ toDerived FieldTwo.point) :=
  ⟨fun e => isEmpty_point_shift_iso.false ((derivedShiftIso FieldTwo.point 1).symm ≪≫ e)⟩

end Published3.PDG

end
