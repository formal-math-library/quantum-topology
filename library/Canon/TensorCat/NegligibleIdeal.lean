/-
The tensor ideal of negligible morphisms of a pivotal linear monoidal category.
-/
import Canon.TensorCat.TensorIdeal
import Canon.TensorCat.Pivotal
import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# The negligible tensor ideal

A morphism `f : X ⟶ Y` of a pivotal category is negligible when the trace of `f ≫ g` vanishes
for every `g : Y ⟶ X`.  In a spherical category the negligible morphisms form a tensor ideal;
the quotient by it is the semisimplification of the category.

`CategoryTheory.TensorIdeal.negligible k C` is the tensor ideal whose members are exactly the
negligible morphisms of the pivotal `k`-linear monoidal category `C`, whenever the negligible
morphisms form a tensor ideal; a tensor ideal is determined by its members, so there is at most
one.  That they do form a tensor ideal in a spherical category is a theorem, proved in
`Canon.Lemmas.TensorCat.NegligibleQuotient`.  When they do not, `negligible k C` is the zero
ideal `⊥`.

The module also holds `CategoryTheory.TensorIdeal.ofTrace tr hcyc`, the tensor ideal of an
arbitrary family `tr` of linear forms on the endomorphism spaces of a linear monoidal category
that is cyclic, with values in any vector space: a morphism belongs to it when all its
two-sided tensor multiples `W ◁ f ▷ Z` have trace zero against every morphism in the opposite
direction.  It is a tensor ideal by the cyclicity of the trace alone, and no duals are needed
for it.
-/

universe w' w v u

namespace CategoryTheory

open MonoidalCategory

namespace TensorIdeal

section OfTrace

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type w'} [AddCommGroup M] [Module k M]

/-- The tensor ideal of a cyclic trace.  Let `tr` be a family of `k`-linear maps from the
endomorphism spaces of a `k`-linear monoidal category to a vector space `M` such that
`tr (f ≫ g) = tr (g ≫ f)` for all `f : X ⟶ Y` and `g : Y ⟶ X`.  A morphism `f : X ⟶ Y` belongs
to the ideal when, for all objects `W`, `Z` and every morphism
`g : (W ⊗ Y) ⊗ Z ⟶ (W ⊗ X) ⊗ Z`, the trace of `(W ◁ f) ▷ Z ≫ g` is zero. -/
def ofTrace (tr : ∀ X : C, (X ⟶ X) →ₗ[k] M)
    (hcyc : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f)) :
    TensorIdeal k C where
  hom X Y :=
    { carrier := {f | ∀ (W Z : C) (g : (W ⊗ Y) ⊗ Z ⟶ (W ⊗ X) ⊗ Z),
        tr ((W ⊗ X) ⊗ Z) ((W ◁ f) ▷ Z ≫ g) = 0}
      add_mem' := fun {a b} ha hb W Z g => by
        have e : (W ◁ (a + b)) ▷ Z ≫ g = (W ◁ a) ▷ Z ≫ g + (W ◁ b) ▷ Z ≫ g := by
          simp [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]
        rw [e, map_add, ha W Z g, hb W Z g, add_zero]
      zero_mem' := fun W Z g => by
        have e : (W ◁ (0 : X ⟶ Y)) ▷ Z ≫ g = 0 := by simp
        rw [e, map_zero]
      smul_mem' := fun c a ha W Z g => by
        have e : (W ◁ (c • a)) ▷ Z ≫ g = c • ((W ◁ a) ▷ Z ≫ g) := by
          simp [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
        rw [e, map_smul, ha W Z g, smul_zero] }
  comp_mem := fun {X Y Z'} {α} hα β γ => by
    refine ⟨fun W Z g => ?_, fun W Z g => ?_⟩
    · have e : (W ◁ (γ ≫ α)) ▷ Z ≫ g = (W ◁ γ) ▷ Z ≫ ((W ◁ α) ▷ Z ≫ g) := by simp
      rw [e, hcyc, Category.assoc]
      exact hα W Z _
    · have e : (W ◁ (α ≫ β)) ▷ Z ≫ g = (W ◁ α) ▷ Z ≫ ((W ◁ β) ▷ Z ≫ g) := by simp
      rw [e]
      exact hα W Z _
  tensor_mem := fun {X Y Z' T} {α} hα β => by
    have hr : ∀ (A : C) (W Z : C) (g : (W ⊗ (Y ⊗ A)) ⊗ Z ⟶ (W ⊗ (X ⊗ A)) ⊗ Z),
        tr _ ((W ◁ (α ▷ A)) ▷ Z ≫ g) = 0 := by
      intro A W Z g
      have e : (W ◁ (α ▷ A)) ▷ Z ≫ g =
          ((α_ W X A).inv ▷ Z ≫ (α_ (W ⊗ X) A Z).hom) ≫ ((W ◁ α) ▷ (A ⊗ Z) ≫
            ((α_ (W ⊗ Y) A Z).inv ≫ (α_ W Y A).hom ▷ Z ≫ g)) := by
        simp
      rw [e, hcyc, Category.assoc]
      exact hα W (A ⊗ Z) _
    have hl : ∀ (A : C) (W Z : C) (g : (W ⊗ (A ⊗ Y)) ⊗ Z ⟶ (W ⊗ (A ⊗ X)) ⊗ Z),
        tr _ ((W ◁ (A ◁ α)) ▷ Z ≫ g) = 0 := by
      intro A W Z g
      have e : (W ◁ (A ◁ α)) ▷ Z ≫ g =
          (α_ W A X).inv ▷ Z ≫ (((W ⊗ A) ◁ α) ▷ Z ≫ ((α_ W A Y).hom ▷ Z ≫ g)) := by
        simp
      rw [e, hcyc, Category.assoc]
      exact hα (W ⊗ A) Z _
    refine ⟨fun W Z g => ?_, fun W Z g => ?_⟩
    · have e : (W ◁ (α ⊗ₘ β)) ▷ Z ≫ g = (W ◁ (α ▷ Z')) ▷ Z ≫ ((W ◁ (Y ◁ β)) ▷ Z ≫ g) := by
        simp [tensorHom_def]
      rw [e]
      exact hr Z' W Z _
    · have e : (W ◁ (β ⊗ₘ α)) ▷ Z ≫ g = (W ◁ (β ▷ X)) ▷ Z ≫ ((W ◁ (T ◁ α)) ▷ Z ≫ g) := by
        simp [tensorHom_def]
      rw [e, hcyc, Category.assoc]
      exact hl T W Z _

end OfTrace

section Bot

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The zero tensor ideal: its only members are the zero morphisms. -/
instance : Bot (TensorIdeal k C) where
  bot :=
    { hom := fun _ _ => ⊥
      comp_mem := fun {_ _ _} {α} hα β γ => by
        obtain rfl : α = 0 := (Submodule.mem_bot k).1 hα
        exact ⟨(Submodule.mem_bot k).2 Limits.comp_zero,
          (Submodule.mem_bot k).2 Limits.zero_comp⟩
      tensor_mem := fun {_ _ _ _} {α} hα β => by
        obtain rfl : α = 0 := (Submodule.mem_bot k).1 hα
        exact ⟨(Submodule.mem_bot k).2 (MonoidalPreadditive.zero_tensor β),
          (Submodule.mem_bot k).2 (MonoidalPreadditive.tensor_zero β)⟩ }

end Bot

open Classical in
/-- The tensor ideal of negligible morphisms of a pivotal `k`-linear monoidal category.  A
morphism `f : X ⟶ Y` is negligible when the left trace of `f ≫ g` is zero for every morphism
`g : Y ⟶ X`.  When the negligible morphisms form a tensor ideal, as they do in every spherical
category, `negligible k C` is that ideal: its members are exactly the negligible morphisms.
A tensor ideal is determined by its members, so there is at most one such ideal.

Convention: when the negligible morphisms do not form a tensor ideal, the zero ideal is taken; the trace is the left trace, which closes the strand on the side of the dual as left tensor factor, and the right trace gives the same ideal.

See more: etingof-ostrik-semisimplification p.4
See more: barrett-westbury-pl-invariants p.7 -/
noncomputable def negligible (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] : TensorIdeal k C :=
  if h : ∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0
  then h.choose else ⊥

end TensorIdeal

end CategoryTheory
