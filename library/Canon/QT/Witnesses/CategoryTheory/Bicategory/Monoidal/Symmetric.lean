import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v u

open CategoryTheory Bicategory MonoidalCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Symmetric

section General

variable (C : Type u) [Category.{v} C]

/-- The invertible 2-cell of `LocallyDiscrete C` given by an equation of morphisms of `C`. -/
def ldIso {a b : LocallyDiscrete C} {f g : a ⟶ b} (h : f.as = g.as) : f ≅ g :=
  eqToIso (Discrete.ext h)

/-- A strong transformation into `LocallyDiscrete C` from components and their naturality. -/
def ldTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ LocallyDiscrete C)
    (app : ∀ x, (F.obj x).as ⟶ (G.obj x).as)
    (nat : ∀ {x y : B} (f : x ⟶ y), (F.map f).as ≫ app y = app x ≫ (G.map f).as) : F ⟶ G where
  app x := ⟨app x⟩
  naturality f := ldIso C (nat f)
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- Strong transformations into `LocallyDiscrete C` with equal components are isomorphic. -/
def ldModIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ LocallyDiscrete C} (η θ : F ⟶ G)
    (h : ∀ x, (η.app x).as = (θ.app x).as) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun x => ldIso C (h x)) (fun _ => Subsingleton.elim _ _)

/-- An adjoint equivalence of pseudofunctors into `LocallyDiscrete C` from a natural family of
isomorphisms of `C`. -/
def ldEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ LocallyDiscrete C)
    (app : ∀ x, (F.obj x).as ≅ (G.obj x).as)
    (nat : ∀ {x y : B} (f : x ⟶ y), (F.map f).as ≫ (app y).hom = (app x).hom ≫ (G.map f).as) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := ldTrans C F G (fun x => (app x).hom) nat)
    (g := ldTrans C G F (fun x => (app x).inv) fun f => by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← nat, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])
    (ldModIso C _ _ fun x => (app x).hom_inv_id.symm)
    (ldModIso C _ _ fun x => (app x).inv_hom_id)

variable [MonoidalCategory C]

/-- The tensor `⊗` of `C` as a pseudofunctor on `LocallyDiscrete C`. -/
def ldTensor : LocallyDiscrete C × LocallyDiscrete C ⥤ᵖ LocallyDiscrete C where
  obj X := ⟨X.1.as ⊗ X.2.as⟩
  map f := ⟨f.1.as ⊗ₘ f.2.as⟩
  map₂ {_ _ f g} η := by
    obtain rfl : f = g := Prod.ext (LocallyDiscrete.eq_of_hom η.1)
      (LocallyDiscrete.eq_of_hom η.2)
    exact 𝟙 _
  mapId _ := ldIso C (id_tensorHom_id _ _)
  mapComp _ _ := ldIso C (tensorHom_comp_tensorHom _ _ _ _).symm
  map₂_id := by intros; exact Subsingleton.elim _ _
  map₂_comp := by intros; exact Subsingleton.elim _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

/-- The tensor and associator `α` of `C` on `LocallyDiscrete C`. -/
def ldS : TensorAssociator (LocallyDiscrete C) :=
  ⟨ldTensor C, ldEquiv C _ _ (fun X => α_ X.1.1.as X.1.2.as X.2.as)
    fun f => associator_naturality f.1.1.as f.1.2.as f.2.as⟩

/-- The pentagon of `C` with `⊗ₘ` in place of whiskering. -/
theorem pentagon_tensorHom (A B D E : C) :
    ((α_ A B D).hom ⊗ₘ 𝟙 E) ≫ (α_ A (B ⊗ D) E).hom ≫ (𝟙 A ⊗ₘ (α_ B D E).hom) =
      (α_ (A ⊗ B) D E).hom ≫ (α_ A B (D ⊗ E)).hom := by
  simp only [tensorHom_id, id_tensorHom, MonoidalCategory.pentagon]

/-- The pentagonator of `LocallyDiscrete C`: the pentagon equation of `C`. -/
def ldπ : Pentagonator (ldS C) :=
  ⟨fun A B D E => ldIso C (pentagon_tensorHom C A.as B.as D.as E.as),
    fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- (SM1) holds in `LocallyDiscrete C`. -/
theorem ldπ_associahedron : (ldπ C).Associahedron := fun _ _ _ _ _ => Subsingleton.elim _ _

/-- The unit `𝟙_ C` and the unitors `λ`, `ρ` of `C` on `LocallyDiscrete C`. -/
def ldU : TensorUnit (ldS C) :=
  ⟨⟨𝟙_ C⟩, ldEquiv C _ _ (fun X => λ_ X.as) fun f => by
      show (𝟙 (𝟙_ C) ⊗ₘ f.as) ≫ _ = _ ≫ f.as
      simpa only [id_tensorHom] using leftUnitor_naturality f.as,
    ldEquiv C _ _ (fun X => ρ_ X.as) fun f => by
      show (f.as ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _ ≫ f.as
      simpa only [tensorHom_id] using rightUnitor_naturality f.as⟩

/-- The 2-unitors of `LocallyDiscrete C`: the triangle equations of `C`. -/
def ldν : TwoUnitors (ldU C) :=
  TwoUnitors.ofInverse (fun A B => ldIso C (by
      show (α_ (𝟙_ C) A.as B.as).hom ≫ (λ_ (A.as ⊗ B.as)).hom = (λ_ A.as).hom ⊗ₘ 𝟙 B.as
      simp only [tensorHom_id]; monoidal)) (fun _ _ => Subsingleton.elim _ _)
    (fun A B => ldIso C (by
      show (α_ A.as (𝟙_ C) B.as).hom ≫ (𝟙 A.as ⊗ₘ (λ_ B.as).hom) = (ρ_ A.as).hom ⊗ₘ 𝟙 B.as
      simp only [tensorHom_id, id_tensorHom]; monoidal)) (fun _ _ => Subsingleton.elim _ _)
    (fun A B => ldIso C (by
      show (α_ A.as B.as (𝟙_ C)).hom ≫ (𝟙 A.as ⊗ₘ (ρ_ B.as).hom) = (ρ_ (A.as ⊗ B.as)).hom
      simp only [id_tensorHom]; monoidal)) (fun _ _ => Subsingleton.elim _ _)

section Braided

variable [BraidedCategory C]

/-- The braiding `β` of `C` on `LocallyDiscrete C`. -/
def ldβ : Braiding (ldS C) :=
  ldEquiv C _ _ (fun X => β_ X.1.as X.2.as) fun _ => BraidedCategory.braiding_naturality _ _

/-- The hexagonators of `LocallyDiscrete C`: the two hexagon equations of `C`. -/
def ldH : Hexagonators (ldβ C) :=
  ⟨fun A B D => ldIso C (by
      show (α_ A.as B.as D.as).hom ≫ (β_ A.as (B.as ⊗ D.as)).hom ≫ (α_ B.as D.as A.as).hom =
        ((β_ A.as B.as).hom ⊗ₘ 𝟙 D.as) ≫ (α_ B.as A.as D.as).hom ≫
          (𝟙 B.as ⊗ₘ (β_ A.as D.as).hom)
      simp only [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_forward]),
    fun _ _ _ => Subsingleton.elim _ _,
    fun A B D => ldIso C (by
      show (α_ A.as B.as D.as).inv ≫ (β_ (A.as ⊗ B.as) D.as).hom ≫ (α_ D.as A.as B.as).inv =
        (𝟙 A.as ⊗ₘ (β_ B.as D.as).hom) ≫ (α_ A.as D.as B.as).inv ≫
          ((β_ A.as D.as).hom ⊗ₘ 𝟙 B.as)
      simp only [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_reverse]),
    fun _ _ _ => Subsingleton.elim _ _⟩

/-- The braided monoidal bicategory `LocallyDiscrete C` of a braided monoidal category `C`. -/
def ldBraided : BraidedMonoidalBicategory (ldS C) (ldπ C) (ldπ_associahedron C) (ldU C) (ldν C) :=
  ⟨ldβ C, ldH C, fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

end Braided

section Symmetric

variable [SymmetricCategory C]

/-- The syllepsis of `LocallyDiscrete C`: `β_{A,B} = β_{B,A}⁻¹` in the symmetric category `C`. -/
def ldσ : Syllepsis (ldβ C) :=
  ⟨fun A B => ldIso C (SymmetricCategory.braiding_swap_eq_inv_braiding B.as A.as),
    fun _ _ => Subsingleton.elim _ _⟩

/-- The sylleptic monoidal bicategory `LocallyDiscrete C` of a symmetric monoidal category. -/
def ldSylleptic :
    SyllepticMonoidalBicategory (ldS C) (ldπ C) (ldπ_associahedron C) (ldU C) (ldν C) :=
  ⟨ldBraided C, ldσ C, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The symmetric monoidal bicategory `LocallyDiscrete C` of a symmetric monoidal category. -/
def ldSymmetric :
    SymmetricMonoidalBicategory (ldS C) (ldπ C) (ldπ_associahedron C) (ldU C) (ldν C) :=
  ⟨ldSylleptic C, fun _ _ => Subsingleton.elim _ _⟩

end Symmetric

end General

/-- The hexagonators of `LocallyDiscrete Type` (cartesian product, braiding the swap). -/
def typeH : Hexagonators (ldβ Type) := ldH Type

/-- The syllepsis of `LocallyDiscrete Type`: the swap is its own inverse. -/
def typeσ : Syllepsis (ldβ Type) := ldσ Type

/-- `LocallyDiscrete Type`, cartesian product and swap, as a braided monoidal bicategory. -/
def typeBraided : BraidedMonoidalBicategory (ldS Type) (ldπ Type) (ldπ_associahedron Type)
    (ldU Type) (ldν Type) :=
  ldBraided Type

/-- `LocallyDiscrete Type`, cartesian product and swap, as a sylleptic monoidal bicategory. -/
def typeSylleptic : SyllepticMonoidalBicategory (ldS Type) (ldπ Type) (ldπ_associahedron Type)
    (ldU Type) (ldν Type) :=
  ldSylleptic Type

/-- `LocallyDiscrete Type`, with cartesian product and swap, as a symmetric monoidal bicategory. -/
def typeSymmetric : SymmetricMonoidalBicategory (ldS Type) (ldπ Type) (ldπ_associahedron Type)
    (ldU Type) (ldν Type) :=
  ldSymmetric Type

/-- The model is not trivial: the braiding of `Bool ⊗ Bool` is not the identity 1-cell. -/
theorem typeβ_bApp_ne :
    (ldβ Type).bApp (⟨Bool⟩ : LocallyDiscrete Type) ⟨Bool⟩ ≠ 𝟙 _ := by
  intro h
  have h₁ : (β_ Bool Bool).hom = 𝟙 (Bool ⊗ Bool) :=
    congrArg (fun f : Discrete (Bool ⊗ Bool ⟶ Bool ⊗ Bool) => f.as) h
  have h' := types_congr_hom h₁ ((true, false) : Bool × Bool)
  simp only [types_id_apply] at h'
  exact absurd (congrArg Prod.fst h') (by decide)

end QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Symmetric

