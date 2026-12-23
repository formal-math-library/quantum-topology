/-
Tests for pseudonatural equivalences with a chosen inverse.
-/
import Canon.Lemmas.StatementNotions.CentralTransformation
import Canon.Lemmas.StatementNotions.ConstantTransformation
import Canon.StatementNotions.PseudonaturalEquivalence
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Tests for pseudonatural equivalences with a chosen inverse

The equivalence has the given transformation, and every adjoint equivalence arises in this way. The
inverse depends on no choice up to a unique isomorphism. For an element of a commutative monoid it
is the inverse element, and for a functor it is an inverse up to isomorphism. A natural
transformation of ordinary functors belongs to an equivalence exactly if it is invertible; for the
associator of a monoidal category the inverse moves the brackets back.
-/

noncomputable section

namespace StatementNotions.PseudonaturalEquivalenceSanity

open CategoryTheory Bicategory CentralTransformation
open scoped Pseudofunctor.StrongTrans

/-! ### The transformation -/

section General

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C} (θ : F ⟶ G)

/-- **The transformation of the equivalence is the given one.** -/
theorem hom_eq (h : Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence θ) :
    (equivalenceOfTrans θ h).hom = θ := rfl

/-- **Only pseudonatural equivalences belong to an equivalence.** -/
theorem exists_equivalence_iff :
    (∃ e : F ≌ G, e.hom = θ) ↔ ∃ h, (equivalenceOfTrans θ h).hom = θ := by
  refine ⟨?_, fun ⟨_, h⟩ => ⟨_, h⟩⟩
  rintro ⟨e, rfl⟩
  exact ⟨fun X => ⟨.mkOfAdjointifyCounit (appIso e.unit X) (appIso e.counit X), rfl⟩, rfl⟩

end General

/-! ### The inverse -/

section Inverse

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- The inverse of an adjoint equivalence is isomorphic to every other one, by one isomorphism that
is compatible with the counits. -/
theorem existsUnique_iso (e : a ≌ b) {g : b ⟶ a} (c : g ≫ e.hom ≅ 𝟙 b) :
    ∃! i : g ≅ e.inv, i.hom ▷ e.hom ≫ e.counit.hom = c.hom := by
  refine ⟨(ρ_ g).symm ≪≫ whiskerLeftIso g e.unit ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso c _ ≪≫
    λ_ _, ?_, fun i hi => Iso.ext ?_⟩
  · change ((ρ_ g).inv ≫ g ◁ e.unit.hom ≫ (α_ g e.hom e.inv).inv ≫ c.hom ▷ e.inv ≫
      (λ_ e.inv).hom) ▷ e.hom ≫ e.counit.hom = c.hom
    calc _ = 𝟙 _ ⊗≫ g ◁ (e.unit.hom ▷ e.hom) ⊗≫
          (c.hom ▷ (e.inv ≫ e.hom) ≫ 𝟙 b ◁ e.counit.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ g ◁ leftZigzag e.unit.hom e.counit.hom ⊗≫ c.hom := by
          rw [← whisker_exchange, leftZigzag]
          bicategory
      _ = c.hom := by
          rw [Equivalence.left_triangle_hom]
          bicategory
  · calc i.hom = 𝟙 _ ⊗≫ i.hom ⊗≫ rightZigzag e.unit.hom e.counit.hom ⊗≫ 𝟙 _ := by
          rw [Equivalence.right_triangle_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ (i.hom ▷ 𝟙 a ≫ e.inv ◁ e.unit.hom) ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 _ := by
          rw [rightZigzag]
          bicategory
      _ = 𝟙 _ ⊗≫ g ◁ e.unit.hom ⊗≫ (i.hom ▷ e.hom ≫ e.counit.hom) ▷ e.inv ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          bicategory
      _ = (ρ_ g).inv ≫ g ◁ e.unit.hom ≫ (α_ g e.hom e.inv).inv ≫ c.hom ▷ e.inv ≫
          (λ_ e.inv).hom := by
          rw [hi]
          bicategory

variable {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C}

/-- **The chosen inverse is isomorphic to every other one**, by one isomorphism that is compatible
with the counits. -/
theorem existsUnique_inv_iso (θ : F ⟶ G)
    (h : Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence θ) {θ' : G ⟶ F} (c : θ' ≫ θ ≅ 𝟙 G) :
    ∃! i : θ' ≅ (equivalenceOfTrans θ h).inv,
      i.hom ▷ θ ≫ (equivalenceOfTrans θ h).counit.hom = c.hom :=
  existsUnique_iso (equivalenceOfTrans θ h) c

end Inverse

/-! ### Elements of a commutative monoid -/

section Central

variable {N : Type} [CommMonoid N] (x : N)

/-- **An element belongs to an equivalence exactly if it is invertible.** -/
theorem exists_element_iff (a) :
    (∃ h, element ((equivalenceOfTrans (central x) h).hom.app a) = x) ↔ IsUnit x :=
  ⟨fun ⟨h, _⟩ => (isPseudonaturalEquivalence_central_iff x).1 h,
    fun h => ⟨(isPseudonaturalEquivalence_central_iff x).2 h, rfl⟩⟩

/-- **The components of its equivalence are the element.** -/
theorem element_hom (h) (a) : element ((equivalenceOfTrans (central x) h).hom.app a) = x := rfl

/-- **The components of the inverse are the inverse element.** -/
theorem mul_element_inv (h) (a) :
    x * element ((equivalenceOfTrans (central x) h).inv.app a) = 1 :=
  element_eq_of_iso (appIso (equivalenceOfTrans (central x) h).counit a)

end Central

/-! ### Functors -/

section Functors

universe v u

variable {X Y : Type u} [Category.{v} X] [Category.{v} Y] (f : X ⥤ Y)

/-- **A functor belongs to an equivalence exactly if it is an equivalence of categories.** -/
theorem exists_functor_iff (a) :
    (∃ h, ((equivalenceOfTrans (constantTrans f.toCatHom) h).hom.app a).toFunctor = f) ↔
      f.IsEquivalence :=
  ⟨fun ⟨h, _⟩ => (isPseudonaturalEquivalence_constantTrans_iff f).1 h,
    fun h => ⟨(isPseudonaturalEquivalence_constantTrans_iff f).2 h, rfl⟩⟩

/-- **Its inverse is an inverse functor**, up to isomorphism. -/
theorem nonempty_inv_iso (h) (a) :
    let g := ((equivalenceOfTrans (constantTrans f.toCatHom) h).inv.app a).toFunctor
    Nonempty (𝟭 X ≅ f ⋙ g) ∧ Nonempty (g ⋙ f ≅ 𝟭 Y) :=
  ⟨⟨Cat.Hom.toNatIso (appIso (equivalenceOfTrans (constantTrans f.toCatHom) h).unit a)⟩,
    ⟨Cat.Hom.toNatIso (appIso (equivalenceOfTrans (constantTrans f.toCatHom) h).counit a)⟩⟩

open Codiscrete in
/-- **Of two isomorphic points the equivalence picks the given one**, although the inclusions of the
two are isomorphic. -/
theorem obj_hom (b : Bool) (h) (a) : ((equivalenceOfTrans (constantTrans
    (functorOfFun fun _ : Unit => b).toCatHom) h).hom.app a).toFunctor.obj ⟨()⟩ = ⟨b⟩ := rfl

open Codiscrete in
/-- **The inclusion of one of two isomorphic points belongs to an equivalence**, although it is not
surjective on objects. -/
theorem exists_not_surjective (a) : ∃ h, ¬ Function.Surjective ((equivalenceOfTrans
    (constantTrans (functorOfFun fun _ : Unit => true).toCatHom) h).hom.app a).toFunctor.obj :=
  ⟨(isPseudonaturalEquivalence_constantTrans_iff _).2 (CategoryTheory.Equivalence.mk _
    (functorOfFun fun _ : Bool => ()) natIso natIso).isEquivalence_functor,
    fun h => (h ⟨false⟩).elim fun _ e => Bool.noConfusion (congrArg Codiscrete.as e)⟩

end Functors

end StatementNotions.PseudonaturalEquivalenceSanity

/-! ### Natural transformations -/

namespace Supplements.PseudonaturalEquivalenceSanity

open CategoryTheory Bicategory MonoidalCategory StatementNotions CentralTransformation
open scoped Pseudofunctor.StrongTrans

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}

/-- A natural transformation as a pseudonatural one: both categories have only identities as
2-morphisms. -/
def natural (τ : F ⟶ G) : F.toPseudofunctor ⟶ G.toPseudofunctor where
  app X := (τ.app X.as).toLoc
  naturality f := eqToIso (congrArg Discrete.mk (τ.naturality f.as))
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

theorem eq_of_iso {X Y : LocallyDiscrete D} {f g : X ⟶ Y} (i : f ≅ g) : f.as = g.as :=
  congrArg Discrete.as (LocallyDiscrete.eq_of_hom i.hom)

/-- **A natural transformation belongs to an equivalence exactly if it is invertible.** -/
theorem exists_natural_iff (τ : F ⟶ G) :
    (∃ h, ∀ X, ((equivalenceOfTrans (natural τ) h).hom.app ⟨X⟩).as = τ.app X) ↔ IsIso τ := by
  constructor
  · rintro ⟨h, -⟩
    have (X : C) : IsIso (τ.app X) :=
      ⟨((equivalenceOfTrans (natural τ) h).inv.app ⟨X⟩).as,
        (eq_of_iso (appIso (equivalenceOfTrans (natural τ) h).unit ⟨X⟩)).symm,
        eq_of_iso (appIso (equivalenceOfTrans (natural τ) h).counit ⟨X⟩)⟩
    exact NatIso.isIso_of_isIso_app τ
  · intro
    refine ⟨fun X => ⟨.mkOfAdjointifyCounit (g := ((inv τ).app X.as).toLoc)
      (eqToIso (congrArg Discrete.mk ?_)) (eqToIso (congrArg Discrete.mk ?_)), rfl⟩, fun _ => rfl⟩
    · exact (NatTrans.congr_app (IsIso.hom_inv_id τ) X.as).symm
    · exact NatTrans.congr_app (IsIso.inv_hom_id τ) X.as

/-- **The inverse of the associator of a monoidal category moves the brackets back.** -/
theorem inv_associator (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M] (x y z : M) (h) :
    ((equivalenceOfTrans (natural (associatorNatIso M).hom) h).inv.app ⟨(x, y, z)⟩).as =
      (α_ x y z).inv := by
  have e : (α_ x y z).hom ≫ _ = 𝟙 _ :=
    (eq_of_iso (appIso (equivalenceOfTrans _ h).unit ⟨(x, y, z)⟩)).symm
  exact ((Iso.eq_inv_comp _).2 e).trans (Category.comp_id _)

end Supplements.PseudonaturalEquivalenceSanity

end
