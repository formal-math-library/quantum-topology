import Canon.Lemmas.Links2.Semigroupal.Examples
import Canon.Published2.Semigroupal.UnitConstraint
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Logic.Equiv.Nat

/-!
# Tests for the unit constraints of a semigroup category

* The equations which single out the unit constraints.
* Tensoring with an object that can be cancelled is an equivalence.
* The components for a commutative group, and for the unit of a monoidal category with any
  isomorphism `ι`.
* For sets, `ℕ` is isomorphic to its square, but it cannot be cancelled.
-/

namespace Published2.Semigroupal.Tests

universe v u

open CategoryTheory MonoidalCategory
open CategoryTheory.SemigroupCategory (tensor associator)
open scoped CategoryTheory.Prod

section General

variable {C : Type u} [Category.{v} C] [SemigroupCategory C] (e : C) (ι : tensor.obj (e, e) ≅ e)

section Left

variable [(Prod.sectR e C ⋙ tensor).Full] [(Prod.sectR e C ⋙ tensor).Faithful]

/-- The component `l_X` is the one morphism with `id_e ⊗ l_X = (ι ⊗ id_X) ∘ a⁻¹`. -/
theorem eq_leftUnitConstraint_iff {X : C} (l : tensor.obj (e, X) ⟶ X) :
    l = (leftUnitConstraint e ι).hom.app X ↔
      tensor.map (𝟙 e ×ₘ l) = (associator e e X).inv ≫ tensor.map (ι.hom ×ₘ 𝟙 X) := by
  have h : tensor.map (𝟙 e ×ₘ (leftUnitConstraint e ι).hom.app X) =
      (associator e e X).inv ≫ tensor.map (ι.hom ×ₘ 𝟙 X) :=
    (Prod.sectR e C ⋙ tensor).map_preimage _
  rw [← h]
  exact ⟨fun hl => by rw [hl]; rfl, fun hl => (Prod.sectR e C ⋙ tensor).map_injective hl⟩

include ι in
/-- An object that can be cancelled on the left is a left unit: tensoring with it is an equivalence,
as required of a unit object. -/
theorem isEquivalence_left : (Prod.sectR e C ⋙ tensor).IsEquivalence :=
  Functor.isEquivalence_of_iso (leftUnitConstraint e ι).symm

end Left

section Right

variable [(Prod.sectL C e ⋙ tensor).Full] [(Prod.sectL C e ⋙ tensor).Faithful]

/-- The component `r_X` is the one morphism with `r_X ⊗ id_e = (id_X ⊗ ι) ∘ a`. -/
theorem eq_rightUnitConstraint_iff {X : C} (r : tensor.obj (X, e) ⟶ X) :
    r = (rightUnitConstraint e ι).hom.app X ↔
      tensor.map (r ×ₘ 𝟙 e) = (associator X e e).hom ≫ tensor.map (𝟙 X ×ₘ ι.hom) := by
  have h : tensor.map ((rightUnitConstraint e ι).hom.app X ×ₘ 𝟙 e) =
      (associator X e e).hom ≫ tensor.map (𝟙 X ×ₘ ι.hom) :=
    (Prod.sectL C e ⋙ tensor).map_preimage _
  rw [← h]
  exact ⟨fun hl => by rw [hl]; rfl, fun hl => (Prod.sectL C e ⋙ tensor).map_injective hl⟩

include ι in
/-- An object that can be cancelled on the right is a right unit: tensoring with it is an
equivalence, as required of a unit object. -/
theorem isEquivalence_right : (Prod.sectL C e ⋙ tensor).IsEquivalence :=
  Functor.isEquivalence_of_iso (rightUnitConstraint e ι).symm

end Right

end General

section CommGroup

attribute [local instance] SemigroupCategory.ofCommGroup

/-- Value: for a commutative group `A` as semigroup category, every element `ι` of `A` is an
isomorphism from the square of the object, and it is also the left unit constraint. -/
theorem leftUnitConstraint_ofCommGroup (A : Type) [CommGroup A]
    (ι : SingleObj.star A ≅ SingleObj.star A) :
    ∃ (_ : (Prod.sectR (SingleObj.star A) (SingleObj A) ⋙ tensor).Full)
      (_ : (Prod.sectR (SingleObj.star A) (SingleObj A) ⋙ tensor).Faithful),
      (leftUnitConstraint (SingleObj.star A) ι).hom.app (SingleObj.star A) = ι.hom := by
  have h₁ : (Prod.sectR (SingleObj.star A) (SingleObj A) ⋙ tensor).Full :=
    ⟨fun f => ⟨f, one_mul (f : A)⟩⟩
  have h₂ : (Prod.sectR (SingleObj.star A) (SingleObj A) ⋙ tensor).Faithful :=
    ⟨fun {_ _} f g h => ((one_mul (f : A)).symm.trans h).trans (one_mul (g : A))⟩
  refine ⟨h₁, h₂, ((eq_leftUnitConstraint_iff _ ι _).2 ?_).symm⟩
  change (1 * ι.hom : A) = (ι.hom * 1 : A) * 1
  simp

/-- Value: for a commutative group `A` as semigroup category, every element `ι` of `A` is also the
right unit constraint. -/
theorem rightUnitConstraint_ofCommGroup (A : Type) [CommGroup A]
    (ι : SingleObj.star A ≅ SingleObj.star A) :
    ∃ (_ : (Prod.sectL (SingleObj A) (SingleObj.star A) ⋙ tensor).Full)
      (_ : (Prod.sectL (SingleObj A) (SingleObj.star A) ⋙ tensor).Faithful),
      (rightUnitConstraint (SingleObj.star A) ι).hom.app (SingleObj.star A) = ι.hom := by
  have h₁ : (Prod.sectL (SingleObj A) (SingleObj.star A) ⋙ tensor).Full :=
    ⟨fun f => ⟨f, mul_one (f : A)⟩⟩
  have h₂ : (Prod.sectL (SingleObj A) (SingleObj.star A) ⋙ tensor).Faithful :=
    ⟨fun {_ _} f g h => ((mul_one (f : A)).symm.trans h).trans (mul_one (g : A))⟩
  refine ⟨h₁, h₂, ((eq_rightUnitConstraint_iff _ ι _).2 ?_).symm⟩
  change (ι.hom * 1 : A) = (1 * ι.hom : A) * 1
  simp

end CommGroup

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] SemigroupCategory.ofMonoidal
  SemigroupCategory.isEquivalence_tensorUnit_left SemigroupCategory.isEquivalence_tensorUnit_right

/-- For the unit of a monoidal category and the isomorphism `ι = λ ≫ u`, where `u` is an
automorphism of the unit, the left unit constraint is the left unitor after `u ⊗ id`. -/
theorem leftUnitConstraint_tensorUnit (u : 𝟙_ C ≅ 𝟙_ C) (X : C) :
    (leftUnitConstraint (𝟙_ C) (λ_ (𝟙_ C) ≪≫ u)).hom.app X = u.hom ▷ X ≫ (λ_ X).hom := by
  refine ((eq_leftUnitConstraint_iff _ _ _).2 ?_).symm
  change 𝟙 (𝟙_ C) ⊗ₘ (u.hom ▷ X ≫ (λ_ X).hom) =
    (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (((λ_ (𝟙_ C)).hom ≫ u.hom) ⊗ₘ 𝟙 X)
  rw [id_tensorHom, tensorHom_id, ← leftUnitor_naturality, whiskerLeft_comp, comp_whiskerRight,
    Iso.eq_inv_comp, ← associator_naturality_middle_assoc, triangle, unitors_equal]

/-- For the unit of a monoidal category and the isomorphism `ι = λ ≫ u`, where `u` is an
automorphism of the unit, the right unit constraint is the right unitor after `id ⊗ u`. -/
theorem rightUnitConstraint_tensorUnit (u : 𝟙_ C ≅ 𝟙_ C) (X : C) :
    (rightUnitConstraint (𝟙_ C) (λ_ (𝟙_ C) ≪≫ u)).hom.app X = X ◁ u.hom ≫ (ρ_ X).hom := by
  refine ((eq_rightUnitConstraint_iff _ _ _).2 ?_).symm
  change (X ◁ u.hom ≫ (ρ_ X).hom) ⊗ₘ 𝟙 (𝟙_ C) =
    (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ (𝟙 X ⊗ₘ ((λ_ (𝟙_ C)).hom ≫ u.hom))
  have h : u.hom ▷ 𝟙_ C = 𝟙_ C ◁ u.hom := by
    rw [← cancel_mono (λ_ (𝟙_ C)).hom, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality]
  rw [id_tensorHom, tensorHom_id, comp_whiskerRight, whiskerLeft_comp, triangle_assoc,
    ← whisker_exchange, whisker_assoc, h, tensor_whiskerLeft]

/-- For sets, `ℕ` is isomorphic to its square, but it cannot be cancelled: tensoring with it on the
left is not faithful and full. -/
theorem nat_not_unit : Nonempty (tensor.obj (ℕ, ℕ) ≅ ℕ) ∧
    ¬((Prod.sectR ℕ Type ⋙ tensor).Full ∧ (Prod.sectR ℕ Type ⋙ tensor).Faithful) := by
  refine ⟨⟨Nat.pairEquiv.toIso⟩, fun ⟨_, _⟩ => ?_⟩
  let l : ℕ × PUnit ≅ PUnit := (leftUnitConstraint ℕ Nat.pairEquiv.toIso).app PUnit
  exact absurd (l.toEquiv.injective (Subsingleton.elim (l.toEquiv (0, ⟨⟩)) (l.toEquiv (1, ⟨⟩))))
    (by simp)

end Monoidal

end Published2.Semigroupal.Tests
