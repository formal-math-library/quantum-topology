import Canon.Lemmas.Links2.DeEquivariantization.FreeTensor
import Canon.Published2.FreeModule.Left
import Canon.Published2.FreeModule.Functor
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of the free left module functor

* It is left adjoint to the forgetful functor, with the unit `x ↦ 1 ⊗ x`.
* On the unit object it gives the algebra with its multiplication.
* In the category of sets the free modules have the right numbers of elements and the right action.
* For a commutative algebra the braiding identifies free left and free right modules.
-/

namespace Published2.FreeLeftSanity

universe v u

open CategoryTheory MonoidalCategory MonObj Published2.FreeModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The free module functor is left adjoint to the forgetful functor; the unit of the adjunction
inserts the unit of the algebra, and its counit is the action. -/
theorem exists_adjunction : ∃ i : freeLeft A ⊣ Mod.forget (D := C) A,
    (∀ X, i.unit.app X = (λ_ X).inv ≫ η[A] ▷ X) ∧
      ∀ M, (i.counit.app M).hom = ModObj.smul (M := A) (X := M.X) :=
  ⟨DeEquivariantization.adjunction A, fun _ => rfl, fun _ => rfl⟩

/-- The free module on the unit object is the algebra, acting on itself by multiplication. -/
theorem nonempty_iso_regular : Nonempty ((freeLeft A).obj (𝟙_ C) ≅ Mod.regular A) := by
  let f : (freeLeft A).obj (𝟙_ C) ⟶ Mod.regular A := Mod.Hom.mk' (ρ_ A).hom (by
    change ((α_ A A (𝟙_ C)).inv ≫ μ[A] ▷ 𝟙_ C) ≫ (ρ_ A).hom = A ◁ (ρ_ A).hom ≫ μ[A]
    rw [Category.assoc, rightUnitor_naturality]
    monoidal)
  have : IsIso f.hom := (ρ_ A).isIso_hom
  have := DeEquivariantization.isIso_of_isIso_hom f
  exact ⟨asIso f⟩

/-- In sets, a monoid acts on the free module on `X` by multiplication of the first component. -/
theorem smul_apply (A : Type) [MonObj A] (X : Type) (a b : A) (x : X) :
    (ModObj.smul (M := A) (X := ((freeLeft A).obj X).X) : A × (A × X) → A × X) (a, (b, x)) =
      ((μ[A] : A × A → A) (a, b), x) :=
  rfl

/-- In sets, the free module on a set with `n` elements over a monoid with `m` elements has `m n`
elements. -/
theorem card_freeLeft (A : Type) [MonObj A] (X : Type) :
    Nat.card ((freeLeft A).obj X).X = Nat.card A * Nat.card X :=
  Nat.card_prod A X

/-- For a commutative algebra the braiding carries the action on the free left module `A ⊗ X` to the
action on the free right module `X ⊗ A`. -/
theorem smul_braiding [BraidedCategory C] [IsCommMonObj A] (X : C) :
    ModObj.smul (M := A) (X := ((freeLeft A).obj X).X) ≫ (β_ A X).hom =
      A ◁ (β_ A X).hom ≫ (β_ A (X ⊗ A)).hom ≫ ((free A).obj X).act := by
  change ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ (β_ A X).hom =
    A ◁ (β_ A X).hom ≫ (β_ A (X ⊗ A)).hom ≫ (α_ X A A).hom ≫ X ◁ μ[A]
  have h : (β_ A A).hom ≫ μ[A] = μ[A] := IsCommMonObj.mul_comm A
  rw [Category.assoc, BraidedCategory.braiding_naturality_left,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp X (β_ A A).hom, h]

end Published2.FreeLeftSanity
