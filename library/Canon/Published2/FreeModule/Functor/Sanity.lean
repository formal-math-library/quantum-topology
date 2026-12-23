import Canon.Published2.FreeModule.Functor
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the free module functor

* It is left adjoint to the forgetful functor, with the unit `x ↦ x ⊗ 1`.
* On the unit object it gives the algebra with its multiplication.
* Over the trivial algebra it changes nothing.
* In the category of sets the free modules have the right numbers of elements.
-/

namespace Published2.FreeModule.FunctorTests

universe v u

open CategoryTheory MonoidalCategory MonObj TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The free module functor is left adjoint to the forgetful functor; the unit of the adjunction
inserts the unit of the algebra, and its counit is the action. -/
theorem exists_adjunction : ∃ i : free A ⊣ RightMod.forget A,
    (∀ X, i.unit.app X = (ρ_ X).inv ≫ X ◁ η[A]) ∧ ∀ M, (i.counit.app M).1 = M.act :=
  ⟨Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X => (ρ_ X).inv ≫ X ◁ η[A]
          naturality := fun X Y f => by
            change f ≫ (ρ_ Y).inv ≫ Y ◁ η[A] = ((ρ_ X).inv ≫ X ◁ η[A]) ≫ f ▷ A
            rw [Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc] }
      counit :=
        { app := fun M => ⟨M.act, by
            change ((α_ M.X A A).hom ≫ M.X ◁ μ[A]) ≫ M.act = M.act ▷ A ≫ M.act
            rw [Category.assoc, M.act_mul, Iso.hom_inv_id_assoc]⟩
          naturality := fun M N f => Subtype.ext f.2.symm }
      left_triangle := by
        ext X
        change ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ 𝟙 _ ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A)
        rw [Category.id_comp, comp_whiskerRight, Category.assoc,
          associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
        monoidal
      right_triangle := by
        ext M
        change ((ρ_ M.X).inv ≫ M.X ◁ η[A]) ≫ 𝟙 _ ≫ M.act = 𝟙 M.X
        rw [Category.id_comp, Category.assoc, M.act_one, Iso.inv_hom_id] },
    fun _ => rfl, fun _ => rfl⟩

/-- The free module on the unit object is the algebra, acting on itself by multiplication. -/
theorem exists_iso_mul : ∃ i : ((free A).obj (𝟙_ C)).X ≅ A,
    ((free A).obj (𝟙_ C)).act ≫ i.hom = i.hom ▷ A ≫ μ[A] :=
  ⟨λ_ A, by
    change ((α_ (𝟙_ C) A A).hom ≫ 𝟙_ C ◁ μ[A]) ≫ (λ_ A).hom = (λ_ A).hom ▷ A ≫ μ[A]
    monoidal⟩

/-- Over the unit object as an algebra, the free module functor followed by the forgetful functor is
isomorphic to the identity. -/
theorem nonempty_free_unit_comp_forget :
    Nonempty (free (𝟙_ C) ⋙ RightMod.forget (𝟙_ C) ≅ 𝟭 C) :=
  ⟨NatIso.ofComponents ρ_ fun f => rightUnitor_naturality f⟩

/-- In sets, the free module on a set with `n` elements over a monoid with `m` elements has `n m`
elements. -/
theorem card_free (A : Type) [MonObj A] (X : Type) :
    Nat.card ((free A).obj X).X = Nat.card X * Nat.card A :=
  Nat.card_prod X A

end Published2.FreeModule.FunctorTests
