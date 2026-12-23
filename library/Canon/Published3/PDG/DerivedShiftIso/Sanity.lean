/-
Tests of the isomorphisms for the shifts of p-DG modules in the derived category.
-/
import Canon.Published3.PDG.DerivedShiftIso
import Canon.Lemmas.Links3.PDG.DerivedShift

/-!
# Tests for the shifts of p-DG modules in the derived category

The isomorphisms are natural in the p-DG module, and they respect the isomorphisms for the shift by
zero and for the shift by a sum.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

open _root_.PDG (Alg Mod HomotopyCategory DerivedCategory toDerived toHomotopy derivedQ)

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

attribute [local instance] gradingShift homotopyGradingShift derivedGradingShift

/-- The isomorphisms are natural. -/
theorem derivedShiftIso_naturality {M N : Mod A} (f : M ⟶ N) (t : ℤ) :
    (shiftFunctor (DerivedCategory A) t).map ((derivedQ A).map ((toHomotopy A).map f)) ≫
        (derivedShiftIso N t).hom =
      (derivedShiftIso M t).hom ≫
        (derivedQ A).map ((toHomotopy A).map ((shiftFunctor (Mod A) t).map f)) :=
  (Localization.Lifting.iso (derivedQ A) (_root_.PDG.quasiIso A)
    (_root_.PDG.homotopyShift A t ⋙ derivedQ A)
    (_root_.PDG.derivedShift A t)).hom.naturality ((toHomotopy A).map f)

/-- The isomorphism for the shift by zero. -/
theorem derivedShiftIso_zero (M : Mod A) :
    (derivedShiftIso M 0).hom ≫
        (derivedQ A).map ((toHomotopy A).map ((shiftFunctorZero (Mod A) ℤ).hom.app M)) =
      (shiftFunctorZero (DerivedCategory A) ℤ).hom.app (toDerived M) :=
  shift_zero_hom M

/-- Two isomorphisms cancel against their inverses. -/
private theorem comp_inv_comp_hom {C : Type*} [Category* C] (G : C ⥤ C) {X P Q Y Z : C} (f : X ⟶ P)
    (g : P ⟶ Q) (β : G.obj Y ≅ Q) (γ : Z ≅ Y) :
    (f ≫ g ≫ β.inv ≫ G.map γ.inv) ≫ G.map γ.hom ≫ β.hom = f ≫ g := by
  simp [← CategoryTheory.Functor.map_comp_assoc]

/-- The isomorphism for the shift by a sum. -/
theorem derivedShiftIso_add (M : Mod A) (s t : ℤ) :
    (shiftFunctorAdd (DerivedCategory A) s t).hom.app (toDerived M) ≫
        (shiftFunctor (DerivedCategory A) t).map (derivedShiftIso M s).hom ≫
          (derivedShiftIso (M.shift s) t).hom =
      (derivedShiftIso M (s + t)).hom ≫
        (derivedQ A).map ((toHomotopy A).map ((shiftFunctorAdd (Mod A) s t).hom.app M)) := by
  have h1 : (shiftFunctorAdd (HomotopyCategory A) s t).hom.app ((toHomotopy A).obj M) =
      (toHomotopy A).map ((shiftFunctorAdd (Mod A) s t).hom.app M) := by
    refine (shiftFunctorAdd_hom_app_obj_of_induced (toHomotopy A) (_root_.PDG.homotopyShift A)
      (fun _ => Quotient.lift.isLift _ _ _) s t M).trans ?_
    refine (Category.id_comp _).trans ((congrArg _ ((Category.id_comp _).trans ?_)).trans
      (Category.comp_id _))
    exact (_root_.PDG.homotopyShift A t).map_id _
  have := Localization.full_whiskeringLeft (derivedQ A) (_root_.PDG.quasiIso A) (DerivedCategory A)
  have := Localization.faithful_whiskeringLeft (derivedQ A) (_root_.PDG.quasiIso A)
    (DerivedCategory A)
  have h2 := shiftFunctorAdd_hom_app_obj_of_induced (derivedQ A) (_root_.PDG.derivedShift A)
    (fun t => Localization.Lifting.iso (derivedQ A) (_root_.PDG.quasiIso A)
      (_root_.PDG.homotopyShift A t ⋙ derivedQ A) (_root_.PDG.derivedShift A t)) s t
    ((toHomotopy A).obj M)
  rw [h1] at h2
  exact (congrArg (· ≫ _) h2).trans (comp_inv_comp_hom (_root_.PDG.derivedShift A t) _ _
    (derivedShiftIso (M.shift s) t) (derivedShiftIso M s))

end Published3.PDG

end
