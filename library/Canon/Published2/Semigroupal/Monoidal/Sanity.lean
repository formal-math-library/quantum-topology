import Canon.CategoryTheory.Monoidal.UnitObject
import Canon.Published2.Semigroupal.Monoidal
import Canon.Published2.Semigroupal.UnitConstraint.Sanity
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for the monoidal category of a semigroup category with a unit

* Its tensor product, unit and unitors; both unit constraints of the unit `e` are `ι` at `e`.
* An object that can be cancelled and is isomorphic to its square is a unit object.
* The unit of a monoidal category gives that monoidal category back.
* The elements of a monoid: the tensor product is the multiplication, in its order.
-/

namespace Published2.Semigroupal.Tests

universe v u

open CategoryTheory MonoidalCategory
open CategoryTheory.SemigroupCategory (tensor associator)
open scoped CategoryTheory.Prod

section General

variable {C : Type u} [Category.{v} C] [SemigroupCategory C] (e : C) (ι : tensor.obj (e, e) ≅ e)
  [(Prod.sectR e C ⋙ tensor).Full] [(Prod.sectR e C ⋙ tensor).Faithful]
  [(Prod.sectL C e ⋙ tensor).Full] [(Prod.sectL C e ⋙ tensor).Faithful]

/-- The tensor product and the unit of the monoidal category with unit `e`. -/
theorem monoidalCategory_values (X Y : C) :
    (monoidalCategory e ι).tensorObj X Y = tensor.obj (X, Y) ∧
      (monoidalCategory e ι).tensorUnit = e ∧
      (monoidalCategory e ι).leftUnitor X = (leftUnitConstraint e ι).app X ∧
      (monoidalCategory e ι).rightUnitor X = (rightUnitConstraint e ι).app X :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both unit constraints of `e` are `ι` at `e`. -/
theorem unitConstraint_self :
    (leftUnitConstraint e ι).hom.app e = ι.hom ∧ (rightUnitConstraint e ι).hom.app e = ι.hom := by
  have h : (leftUnitConstraint e ι).hom.app e = (rightUnitConstraint e ι).hom.app e :=
    letI := monoidalCategory e ι
    unitors_equal
  have hr : (rightUnitConstraint e ι).hom.app e = ι.hom := by
    refine (Prod.sectL C e ⋙ tensor).map_injective
      (((monoidalCategory e ι).triangle e e).symm.trans ?_)
    exact (congrArg _ ((eq_leftUnitConstraint_iff e ι _).1 rfl)).trans (Iso.hom_inv_id_assoc _ _)
  exact ⟨h.trans hr, hr⟩

/-- The associativity constraint of a semigroup category, as a natural isomorphism on triples. -/
def assocIso : tensor.prod (𝟭 C) ⋙ tensor ≅
    prod.associator C C C ⋙ (𝟭 C).prod tensor ⋙ tensor :=
  NatIso.ofComponents (fun X => associator X.1.1 X.1.2 X.2)
    fun f => SemigroupCategory.associator_naturality f.1.1 f.1.2 f.2

/-- An object that can be cancelled on both sides and is isomorphic to its square is a unit object.
Conversely, by the instances for equivalences, every unit object can be cancelled. -/
def unitObject : UnitObject tensor (assocIso (C := C)) where
  obj := e
  ι := ι
  pentagon := SemigroupCategory.pentagon
  isEquivalence_tensorLeft := isEquivalence_left e ι
  isEquivalence_tensorRight := isEquivalence_right e ι

end General

section Monoidal

attribute [local instance] SemigroupCategory.ofMonoidal
  SemigroupCategory.isEquivalence_tensorUnit_left SemigroupCategory.isEquivalence_tensorUnit_right

private theorem monoidalCategory_ext {C : Type u} [Category.{v} C] {M N : MonoidalCategory C}
    (h : M.toMonoidalCategoryStruct = N.toMonoidalCategoryStruct) : M = N := by
  cases M; cases N; cases h; rfl

/-- The monoidal category obtained from the unit of a monoidal category is that monoidal
category. -/
theorem monoidalCategory_tensorUnit (C : Type u) [Category.{v} C] [M : MonoidalCategory C] :
    monoidalCategory (𝟙_ C) (λ_ (𝟙_ C)) = M := by
  have h₁ : (fun (X : C) {Y Z : C} (f : Y ⟶ Z) => 𝟙 X ⊗ₘ f) = fun X {_ _} f => X ◁ f := by
    funext X Y Z f
    exact id_tensorHom X f
  have h₂ : (fun {X Y : C} (f : X ⟶ Y) (Z : C) => f ⊗ₘ 𝟙 Z) = fun {_ _} f Z => f ▷ Z := by
    funext X Y f Z
    exact tensorHom_id f Z
  have h₃ : (fun X : C => (leftUnitConstraint (𝟙_ C) (λ_ (𝟙_ C))).app X) = fun X => λ_ X :=
    funext fun X => Iso.ext <|
      (congrArg (fun i => (leftUnitConstraint (𝟙_ C) i).hom.app X) (Iso.trans_refl _).symm).trans
        ((leftUnitConstraint_tensorUnit (Iso.refl _) X).trans (by simp; rfl))
  have h₄ : (fun X : C => (rightUnitConstraint (𝟙_ C) (λ_ (𝟙_ C))).app X) = fun X => ρ_ X :=
    funext fun X => Iso.ext <|
      (congrArg (fun i => (rightUnitConstraint (𝟙_ C) i).hom.app X) (Iso.trans_refl _).symm).trans
        ((rightUnitConstraint_tensorUnit (Iso.refl _) X).trans (by simp; rfl))
  apply monoidalCategory_ext
  change MonoidalCategoryStruct.mk _ (fun X _ _ f => 𝟙 X ⊗ₘ f) (fun f Z => f ⊗ₘ 𝟙 Z) _ _ _
    (fun X => (leftUnitConstraint (𝟙_ C) (λ_ (𝟙_ C))).app X)
    (fun X => (rightUnitConstraint (𝟙_ C) (λ_ (𝟙_ C))).app X) = _
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- Value: for the elements of a monoid `M`, with its unit as unit, the tensor product is the
multiplication of `M`. -/
theorem tensorObj_discrete (M : Type) [Monoid M] (a b : M) :
    ((monoidalCategory (𝟙_ (Discrete M)) (λ_ (𝟙_ (Discrete M)))).tensorObj ⟨a⟩ ⟨b⟩).as = a * b :=
  rfl

end Monoidal

end Published2.Semigroupal.Tests
