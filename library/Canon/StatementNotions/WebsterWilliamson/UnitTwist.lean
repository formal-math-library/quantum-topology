import Canon.StatementNotions.WebsterWilliamson.WeilSheaf
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Twists of Weil sheaves

The tensor product of a Weil sheaf with a sheaf of rank one from the finite field has the same
sections. The geometric Frobenius automorphism acts on them with an additional factor.

## Main definitions

* `WebsterWilliamson.Weil.unitTwist S F u`: the twist by a unit `u`.
-/

open CategoryTheory

noncomputable section

namespace CategoryTheory.Linear

variable {C R : Type*} [Category* C] [Preadditive C] [CommRing R] [Linear R C] (u : Rˣ)

theorem isIso_units_smul {X Y : C} {f : X ⟶ Y} (hf : IsIso f) : IsIso (u • f) :=
  ⟨u⁻¹ • inv f, by simp [units_smul_comp, comp_units_smul],
    by simp [units_smul_comp, comp_units_smul]⟩

theorem comp_units_smul_eq {X Y Z W : C} {f : X ⟶ Y} {g : Y ⟶ W} {f' : X ⟶ Z} {g' : Z ⟶ W}
    (h : f ≫ g = f' ≫ g') : f ≫ (u • g) = (u • f') ≫ g' := by
  rw [comp_units_smul, units_smul_comp, h]

end CategoryTheory.Linear

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (u : Rˣ)

/-- The tensor product of Weil sheaves with the constant sheaf of rank one on which the geometric
Frobenius automorphism acts by the unit `u`. -/
def unitTwist : WeilSystem S F R ⥤ WeilSystem S F R where
  obj V := ⟨⟨V.obj.a, u • V.obj.str⟩, Linear.isIso_units_smul u V.property⟩
  map φ := ObjectProperty.homMk ⟨φ.hom.f, Linear.comp_units_smul_eq u φ.hom.h⟩

instance : (unitTwist S F u).Additive where

end WebsterWilliamson.Weil
