/-
Tests of the maps from free modules that absorb the monodromy.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Published5.AbsorbsMonodromy

/-!
# Tests of the maps from free modules that absorb the monodromy

* The action of a module absorbs the monodromy exactly if the module is local: this gives the
  notion of the sources back.
* A module is local exactly if every map to it from a free module absorbs the monodromy.
* The identity of the free module on `X` absorbs the monodromy exactly if `X` centralizes the
  algebra.
* Over a commutative algebra a quotient of a free module is local exactly if the quotient map
  absorbs the monodromy.
* In the toric code with the algebra `𝟙 ⊕ e` the identity of the free module on `e` absorbs the
  monodromy, and that of the free module on `m` does not.
-/

namespace Published5.AbsorbsMonodromySanity

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj TensorCat TensorCat.RightMod FreeModule

section Free

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The map of modules from the free module on `X` that extends a morphism from `X` to a
module. -/
def extend {X : C} {M : RightMod A} (g : X ⟶ M.X) : free A X ⟶ M :=
  ⟨g ▷ A ≫ M.act, by
    change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ g ▷ A ≫ M.act = (g ▷ A ≫ M.act) ▷ A ≫ M.act
    rw [Category.assoc, whisker_exchange_assoc, M.act_mul, comp_whiskerRight, Category.assoc,
      associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]⟩

/-- The generators `X` of the free module `X ⊗ A`. -/
def generators (A : C) [MonObj A] (X : C) : X ⟶ (free A X).X :=
  (ρ_ X).inv ≫ X ◁ η[A]

theorem generators_whiskerRight_act (X : C) :
    generators A X ▷ A ≫ (free A X).act = 𝟙 (X ⊗ A) := by
  change ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A)
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
  monoidal

/-- Every map from a free module is the extension of its restriction to the generators. -/
theorem extend_restrict {X : C} {M : RightMod A} (f : free A X ⟶ M) :
    extend (generators A X ≫ f.1) = f := by
  refine Subtype.ext ?_
  change (generators A X ≫ f.1) ▷ A ≫ M.act = f.1
  rw [comp_whiskerRight, Category.assoc, ← f.2]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f.1) (generators_whiskerRight_act X)).trans (Category.id_comp _))

/-- The action of a module, as a map from the free module on its underlying object. -/
def action (M : RightMod A) : free A M.X ⟶ M :=
  ⟨M.act, by
    change ((α_ M.X A A).hom ≫ M.X ◁ μ[A]) ≫ M.act = M.act ▷ A ≫ M.act
    rw [Category.assoc, M.act_mul, Iso.hom_inv_id_assoc]⟩

end Free

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

/-- The notion of the sources: the action of a module absorbs the monodromy exactly if the module
is local. -/
theorem absorbsMonodromy_action_iff (M : RightMod A) :
    AbsorbsMonodromy (action M) ↔ isLocal A M :=
  Iff.rfl

/-- Every map from a free module to a local module absorbs the monodromy. -/
theorem absorbsMonodromy_of_isLocal {X : C} {M : RightMod A} (hM : isLocal A M)
    (f : free A X ⟶ M) : AbsorbsMonodromy f := by
  have hM' : (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act := hM
  rw [← extend_restrict f]
  change (β_ X A).hom ≫ (β_ A X).hom ≫ (generators A X ≫ f.1) ▷ A ≫ M.act =
    (generators A X ≫ f.1) ▷ A ≫ M.act
  rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc, hM']

/-- A module is local exactly if every map to it from a free module absorbs the monodromy. -/
theorem isLocal_iff_forall_absorbsMonodromy (M : RightMod A) :
    isLocal A M ↔ ∀ (X : C) (f : free A X ⟶ M), AbsorbsMonodromy f :=
  ⟨fun h _ f => absorbsMonodromy_of_isLocal h f, fun h => h M.X (action M)⟩

/-- A map that absorbs the monodromy still does so when a map of modules follows it. -/
theorem absorbsMonodromy_comp {X : C} {M N : RightMod A} {f : free A X ⟶ M}
    (hf : AbsorbsMonodromy f) (g : M ⟶ N) : AbsorbsMonodromy (f ≫ g) := by
  have hf' : (β_ X A).hom ≫ (β_ A X).hom ≫ f.1 = f.1 := hf
  exact (congrArg ((β_ X A).hom ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.1) hf'))

/-- The identity of the free module on `X` absorbs the monodromy exactly if `X` centralizes the
algebra. -/
theorem absorbsMonodromy_id_iff (X : C) :
    AbsorbsMonodromy (𝟙 (free A X)) ↔ Centralize X A := by
  change (β_ X A).hom ≫ (β_ A X).hom ≫ 𝟙 (X ⊗ A) = 𝟙 (X ⊗ A) ↔
    (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A)
  rw [Category.comp_id]

/-- The double braiding of the object `X ⊗ A` with a commutative algebra `A`, followed by the
action, is the double braiding of `X` with `A`, up to the braiding of `A` with itself. -/
theorem doubleBraiding_free_act [IsCommMonObj A] (X : C) :
    (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      ((α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv) ≫
        ((β_ X A).hom ≫ (β_ A X).hom) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]
  rw [← MonoidalCategory.whiskerLeft_comp, IsCommMonObj.mul_comm]

/-- Over a commutative algebra, let `f` be a map from a free module that stays an epimorphism after
tensoring with the algebra, as every quotient map does in a fusion category.  It absorbs the
monodromy exactly if its target is a local module. -/
theorem absorbsMonodromy_iff_isLocal_of_epi [IsCommMonObj A] {X : C} {M : RightMod A}
    (f : free A X ⟶ M) (hepi : Epi ((forget A).map f ▷ A)) :
    AbsorbsMonodromy f ↔ isLocal A M := by
  refine ⟨fun hf => ?_, fun h => absorbsMonodromy_of_isLocal h f⟩
  obtain ⟨f, h2⟩ := f
  change X ⊗ A ⟶ M.X at f
  change Epi (f ▷ A) at hepi
  change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f = f ▷ A ≫ M.act at h2
  change (β_ X A).hom ≫ (β_ A X).hom ≫ f = f at hf
  change (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act
  have h := congrArg (· ≫ f) (doubleBraiding_free_act (A := A) X)
  simp only [Category.assoc] at h h2
  rw [← cancel_epi (f ▷ A), braiding_naturality_left_assoc, braiding_naturality_right_assoc, ← h2,
    h, h2, ← comp_whiskerRight_assoc, Category.assoc, hf, ← h2, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, IsCommMonObj.mul_comm]

/-- In a symmetric category every map from a free module absorbs the monodromy. -/
theorem absorbsMonodromy_of_symmetric {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] {B : D} [MonObj B] {X : D} {M : RightMod B} (f : free B X ⟶ M) :
    AbsorbsMonodromy f := by
  obtain ⟨f, -⟩ := f
  change (β_ X B).hom ≫ (β_ B X).hom ≫ f = f
  exact SymmetricCategory.symmetry_assoc X B f

end Braided

section Toric

open ToricRep

/-- In the toric code the identity of the free module on the electric line over `𝟙 ⊕ e` absorbs
the monodromy. -/
theorem toric_absorbsMonodromy_e : AbsorbsMonodromy (𝟙 (free chargeAlg e)) :=
  (absorbsMonodromy_id_iff e).2 braiding_e_chargeAlg

/-- In the toric code the identity of the free module on the magnetic line over `𝟙 ⊕ e` does not
absorb the monodromy. -/
theorem toric_not_absorbsMonodromy_m : ¬ AbsorbsMonodromy (𝟙 (free chargeAlg m)) := fun h =>
  have hc : Centralize m chargeAlg := (absorbsMonodromy_id_iff m).1 h
  braiding_m_chargeAlg_ne hc

/-- The condition is one on the map, not on the free module: over `𝟙 ⊕ e` the zero map from the
free module on the magnetic line absorbs the monodromy. -/
theorem toric_absorbsMonodromy_zero (M : RightMod chargeAlg) :
    AbsorbsMonodromy (0 : free chargeAlg m ⟶ M) := by
  change (β_ m chargeAlg).hom ≫ (β_ chargeAlg m).hom ≫ (0 : m ⊗ chargeAlg ⟶ M.X) = 0
  rw [Limits.comp_zero, Limits.comp_zero]

end Toric

end Published5.AbsorbsMonodromySanity
