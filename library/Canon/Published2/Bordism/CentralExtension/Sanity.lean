/-
Tests for central extensions of the bordism category.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Canon.Bordism.TwoDim
import Canon.Published2.Bordism.CentralExtension

/-!
# Tests for central extensions of the bordism category

* In every central extension the group acts on the morphisms.  The action is central: it may be
  moved from one factor of a composite to the other.  It does not change the underlying bordism,
  and two morphisms over one bordism differ by exactly one element of the group.
* Over a closed manifold the lifts are a torsor: two endomorphisms of the unit over one closed
  manifold differ by exactly one element of the group.
* The endomorphisms of an object over the identity of its manifold are the elements of the group,
  and they commute with all endomorphisms: the automorphism groups are central extensions.
* The forgetful functor is faithful exactly when the group is trivial.  So the bordism category
  itself, with the identity functor, is no central extension by the integers.
* The split extension: a morphism is a class of bordisms with an element of the group, and the
  elements add up.  It is a central extension in every dimension, for every group.
-/

noncomputable section

namespace Published2.Bordism.CentralExtensionSanity

open BordismB CategoryTheory MonoidalCategory

section Action

attribute [local instance] CentralExtension.category CentralExtension.monoidalCategory
  CentralExtension.symmetricCategory CentralExtension.braided

variable {m : ℕ} {A : Type*} [AddCommGroup A] (E : CentralExtension m A) {X Y Z : E.Obj}

/-- The action of an element of the group on a morphism. -/
def act (a : A) (f : X ⟶ Y) : X ⟶ Y :=
  (λ_ X).inv ≫ (E.scalar (.ofAdd a) ⊗ₘ f) ≫ (λ_ Y).hom

/-- The element zero acts as the identity. -/
theorem act_zero (f : X ⟶ Y) : act E 0 f = f := by
  have h : E.scalar (.ofAdd (0 : A)) = 𝟙 (𝟙_ E.Obj) := E.scalar.map_one
  rw [act, h, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- **The action is central**: on a composite the elements add up. -/
theorem act_comp_act (a b : A) (f : X ⟶ Y) (g : Y ⟶ Z) :
    act E a f ≫ act E b g = act E (a + b) (f ≫ g) := by
  have h : E.scalar (.ofAdd (a + b)) = E.scalar (.ofAdd a) ≫ E.scalar (.ofAdd b) := by
    rw [add_comm]
    exact E.scalar.map_mul (.ofAdd b) (.ofAdd a)
  simp only [act, Category.assoc, Iso.hom_inv_id_assoc, h, tensorHom_comp_tensorHom_assoc]

/-- The action may be moved from one factor of a composite to the other. -/
theorem act_comp (a : A) (f : X ⟶ Y) (g : Y ⟶ Z) :
    act E a f ≫ g = f ≫ act E a g ∧ act E a f ≫ g = act E a (f ≫ g) := by
  have h₁ := act_comp_act E a 0 f g
  have h₂ := act_comp_act E 0 a f g
  rw [act_zero, add_zero] at h₁
  rw [act_zero, zero_add] at h₂
  exact ⟨h₁.trans h₂.symm, h₁⟩

/-- The action does not change the underlying bordism. -/
theorem forget_map_act (a : A) (f : X ⟶ Y) : E.forget.map (act E a f) = E.forget.map f := by
  have h : E.forget.map (E.scalar (.ofAdd a) ▷ X) = 𝟙 _ := by
    rw [Functor.Monoidal.map_whiskerRight]
    erw [E.map_scalar a]
    rw [id_whiskerRight, Category.id_comp, Functor.Monoidal.δ_μ]
  have e : act E a f = (λ_ X).inv ≫ E.scalar (.ofAdd a) ▷ X ≫ (λ_ X).hom ≫ f := by
    rw [act, tensorHom_def, Category.assoc, leftUnitor_naturality]
  rw [e, Functor.map_comp, Functor.map_comp, Functor.map_comp, h, Category.id_comp,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- **The lifts of a bordism are a torsor**: two morphisms lie over one bordism exactly when they
differ by an element of the group, and then by only one. -/
theorem forget_map_eq_iff (f g : X ⟶ Y) :
    E.forget.map f = E.forget.map g ↔ ∃! a, act E a f = g := by
  constructor
  · intro h
    obtain ⟨a, ha, hu⟩ := E.existsUnique_scalar f g h
    refine ⟨a, ?_, fun b hb => hu b ?_⟩
    · show (λ_ X).inv ≫ _ = g
      rw [ha, Iso.inv_hom_id_assoc]
    · rw [← hb, act, Iso.hom_inv_id_assoc]
  · rintro ⟨a, rfl, -⟩
    exact (forget_map_act E a f).symm

/-- **The fibre over a closed manifold is a torsor.**  Two endomorphisms of the unit over one
closed manifold differ by exactly one element of the group. -/
theorem existsUnique_scalar_comp (f g : 𝟙_ E.Obj ⟶ 𝟙_ E.Obj)
    (h : E.forget.map f = E.forget.map g) :
    ∃! a : A, (show 𝟙_ E.Obj ⟶ 𝟙_ E.Obj from E.scalar (.ofAdd a)) ≫ f = g := by
  have key (a : A) : (show 𝟙_ E.Obj ⟶ 𝟙_ E.Obj from E.scalar (.ofAdd a)) ≫ f = act E a f := by
    rw [act, tensorHom_def, Category.assoc, leftUnitor_naturality, MonoidalCategory.unitors_equal,
      rightUnitor_naturality_assoc, ← MonoidalCategory.unitors_equal, Iso.inv_hom_id_assoc]
  simp only [key]
  exact (forget_map_eq_iff E f g).1 h

/-- **The automorphism groups are central extensions.**  An endomorphism of an object lies over the
identity of its manifold exactly when it is given by an element of the group, which is unique, and
the endomorphism of an element of the group commutes with all endomorphisms. -/
theorem endomorphisms (X : E.Obj) :
    (∀ f : X ⟶ X, E.forget.map f = 𝟙 _ ↔ ∃! a, act E a (𝟙 X) = f) ∧
      ∀ (a : A) (f : X ⟶ X), act E a (𝟙 X) ≫ f = f ≫ act E a (𝟙 X) := by
  refine ⟨fun f => ?_, fun a f => ?_⟩
  · rw [← forget_map_eq_iff, CategoryTheory.Functor.map_id, eq_comm]
  · rw [(act_comp E a (𝟙 X) f).2, Category.id_comp, ← (act_comp E a f (𝟙 X)).1,
      (act_comp E a f (𝟙 X)).2, Category.comp_id]

/-- The forgetful functor is faithful exactly when the group is trivial. -/
theorem faithful_forget_iff : E.forget.Faithful ↔ Subsingleton A := by
  constructor
  · refine fun h => ⟨fun a b => ?_⟩
    have ha := E.forget.map_injective (forget_map_act E a (𝟙 (𝟙_ E.Obj)))
    have hb := E.forget.map_injective (forget_map_act E b (𝟙 (𝟙_ E.Obj)))
    exact ((forget_map_eq_iff E (𝟙 (𝟙_ E.Obj)) (𝟙 _)).1 rfl).unique ha hb
  · refine fun _ => ⟨fun {X Y f g} h => ?_⟩
    obtain ⟨a, ha, -⟩ := (forget_map_eq_iff E f g).1 h
    rw [← ha, Subsingleton.elim a 0, act_zero]

/-- **The bordism category is no central extension of itself by the integers**: the forgetful
functor of a central extension by the integers is not faithful. -/
theorem not_faithful_forget (E : CentralExtension m ℤ) : ¬ E.forget.Faithful := fun h =>
  one_ne_zero (((faithful_forget_iff E).1 h).elim (1 : ℤ) 0)

end Action

section Split

/-- The objects of the split extension: closed oriented manifolds. -/
structure Split (m : ℕ) (A : Type) where
  /-- The manifold. -/
  base : ClosedOrientedManifold m

variable {m : ℕ} {A : Type} [AddCommGroup A]

instance : Category (Split m A) where
  Hom M N := (M.base ⟶ N.base) × A
  id M := (𝟙 M.base, 0)
  comp f g := (f.1 ≫ g.1, f.2 + g.2)
  id_comp f := Prod.ext (Category.id_comp f.1) (zero_add f.2)
  comp_id f := Prod.ext (Category.comp_id f.1) (add_zero f.2)
  assoc f g h := Prod.ext (Category.assoc f.1 g.1 h.1) (add_assoc f.2 g.2 h.2)

/-- An isomorphism of the bordism category with the element zero. -/
def liftIso {M N : Split m A} (e : M.base ≅ N.base) : M ≅ N where
  hom := (e.hom, 0)
  inv := (e.inv, 0)
  hom_inv_id := Prod.ext e.hom_inv_id (add_zero 0)
  inv_hom_id := Prod.ext e.inv_hom_id (add_zero 0)

instance : MonoidalCategory (Split m A) where
  tensorObj M N := ⟨M.base ⊗ N.base⟩
  whiskerLeft M _ _ f := (M.base ◁ f.1, f.2)
  whiskerRight f M := (f.1 ▷ M.base, f.2)
  tensorHom f g := (f.1 ⊗ₘ g.1, f.2 + g.2)
  tensorUnit := ⟨𝟙_ (ClosedOrientedManifold m)⟩
  associator M N P := liftIso (α_ M.base N.base P.base)
  leftUnitor M := liftIso (λ_ M.base)
  rightUnitor M := liftIso (ρ_ M.base)
  tensorHom_def f g := Prod.ext (MonoidalCategory.tensorHom_def f.1 g.1) rfl
  id_tensorHom_id M N := Prod.ext (id_tensorHom_id M.base N.base) (add_zero 0)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    Prod.ext (tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1) (add_add_add_comm f₁.2 f₂.2 g₁.2 g₂.2)
  whiskerLeft_id M N := Prod.ext (whiskerLeft_id M.base N.base) rfl
  id_whiskerRight M N := Prod.ext (id_whiskerRight M.base N.base) rfl
  associator_naturality f g h := Prod.ext (associator_naturality f.1 g.1 h.1) <| by
    show f.2 + g.2 + h.2 + 0 = 0 + (f.2 + (g.2 + h.2))
    rw [add_zero, zero_add, add_assoc]
  leftUnitor_naturality f := Prod.ext (leftUnitor_naturality f.1) (add_comm f.2 0)
  rightUnitor_naturality f := Prod.ext (rightUnitor_naturality f.1) (add_comm f.2 0)
  pentagon M N P Q := Prod.ext (pentagon M.base N.base P.base Q.base) <| by
    show (0 : A) + (0 + 0) = 0 + 0
    simp only [add_zero]
  triangle M N := Prod.ext (triangle M.base N.base) (add_zero 0)

instance : SymmetricCategory (Split m A) where
  braiding M N := liftIso (β_ M.base N.base)
  braiding_naturality_right M _ _ f :=
    Prod.ext (BraidedCategory.braiding_naturality_right M.base f.1) (add_comm f.2 0)
  braiding_naturality_left f M :=
    Prod.ext (BraidedCategory.braiding_naturality_left f.1 M.base) (add_comm f.2 0)
  hexagon_forward M N P := Prod.ext (BraidedCategory.hexagon_forward M.base N.base P.base) rfl
  hexagon_reverse M N P := Prod.ext (BraidedCategory.hexagon_reverse M.base N.base P.base) rfl
  symmetry M N := Prod.ext (SymmetricCategory.symmetry M.base N.base) (add_zero 0)

/-- The functor which forgets the elements of the group. -/
def splitForget : Split m A ⥤ ClosedOrientedManifold m where
  obj M := M.base
  map f := f.1

/-- The functor which forgets the elements of the group respects disjoint unions. -/
def splitForgetCore : (splitForget : Split m A ⥤ ClosedOrientedManifold m).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity M N P := by
    have h (A B C : ClosedOrientedManifold m) :
        𝟙 (A ⊗ B) ▷ C ≫ 𝟙 _ ≫ (α_ A B C).hom = (α_ A B C).hom ≫ A ◁ 𝟙 (B ⊗ C) ≫ 𝟙 _ := by
      simp
    exact h M.base N.base P.base
  left_unitality M := by
    have h (A : ClosedOrientedManifold m) :
        (λ_ A).hom = 𝟙 (𝟙_ _) ▷ A ≫ 𝟙 _ ≫ (λ_ A).hom := by simp
    exact h M.base
  right_unitality M := by
    have h (A : ClosedOrientedManifold m) :
        (ρ_ A).hom = A ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫ (ρ_ A).hom := by simp
    exact h M.base

/-- **The split extension** of the bordism category by a group: a morphism is a class of bordisms
with an element of the group. -/
def split (m : ℕ) (A : Type) [AddCommGroup A] : CentralExtension m A where
  Obj := Split m A
  forget := splitForget
  braided :=
    { splitForgetCore.toMonoidal with
      braided M N := by
        have h (A B : ClosedOrientedManifold m) :
            𝟙 (A ⊗ B) ≫ (β_ A B).hom = (β_ A B).hom ≫ 𝟙 (B ⊗ A) := by simp
        exact h M.base N.base }
  scalar :=
    { toFun a := (𝟙 (𝟙_ (ClosedOrientedManifold m)), a.toAdd)
      map_one' := rfl
      map_mul' a b := Prod.ext (Category.comp_id _).symm (add_comm _ _) }
  surjective_obj M := ⟨⟨M⟩, rfl⟩
  surjective_map _ _ f := ⟨(f, 0), rfl⟩
  map_scalar _ := rfl
  existsUnique_scalar {M N} f g h := by
    have key (a : A) : ((𝟙 (𝟙_ (ClosedOrientedManifold m)) ⊗ₘ f.1, a + f.2) :
        (𝟙_ _ ⊗ M.base ⟶ 𝟙_ _ ⊗ N.base) × A).1 ≫ (λ_ N.base).hom = (λ_ M.base).hom ≫ g.1 := by
      rw [id_tensorHom, leftUnitor_naturality]
      exact congrArg (_ ≫ ·) h
    refine ⟨g.2 - f.2, Prod.ext (key 0) ?_, fun a ha => ?_⟩
    · show g.2 - f.2 + f.2 + 0 = 0 + g.2
      rw [sub_add_cancel, add_comm]
    · have : a + f.2 + 0 = 0 + g.2 := congrArg Prod.snd ha
      rw [add_zero, zero_add] at this
      exact eq_sub_of_add_eq this

/-- In the split extension by the integers the disc with the integer `1` and the disc with the
integer `2` are different morphisms over one bordism. -/
theorem split_disc :
    let f (n : ℤ) : (⟨ClosedOrientedManifold.empty 1⟩ : Split 1 ℤ) ⟶ ⟨circle⟩ :=
      (BordismB.Hom.mk disc, n)
    f 1 ≠ f 2 ∧ splitForget.map (f 1) = splitForget.map (f 2) :=
  ⟨fun h => by simpa using congrArg Prod.snd h, rfl⟩

end Split

end Published2.Bordism.CentralExtensionSanity

end
