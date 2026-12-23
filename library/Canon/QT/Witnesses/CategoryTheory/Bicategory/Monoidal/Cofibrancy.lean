import Canon.CategoryTheory.Bicategory.Monoidal.Cofibrancy
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Category.ULift

universe u

open CategoryTheory Bicategory MonoidalCategory
open scoped Pseudofunctor.StrongTrans

namespace QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Cofibrancy

section LocallyDiscreteModel

variable (C : Type u) [Category.{u} C] [MonoidalCategory C]

/-- An invertible 2-cell of `LocallyDiscrete C` from an equation of morphisms of `C`. -/
def ldIso {a b : LocallyDiscrete C} {f g : a ⟶ b} (h : f.as = g.as) : f ≅ g :=
  eqToIso (Discrete.ext h)

/-- The tensor homomorphism `(X, Y) ↦ X ⊗ Y`, `(f, g) ↦ f ⊗ g` of `LocallyDiscrete C`. -/
def ldTensor : LocallyDiscrete C × LocallyDiscrete C ⥤ᵖ LocallyDiscrete C where
  obj X := ⟨X.1.as ⊗ X.2.as⟩
  map f := (f.1.as ⊗ₘ f.2.as).toLoc
  map₂ η := eqToHom (by rw [LocallyDiscrete.eq_of_hom η.1, LocallyDiscrete.eq_of_hom η.2])
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId X := ldIso C (id_tensorHom_id X.1.as X.2.as)
  mapComp f g := ldIso C (tensorHom_comp_tensorHom f.1.as f.2.as g.1.as g.2.as).symm
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

variable {C}

/-- A strong transformation into `LocallyDiscrete C` from natural components. -/
def ldTrans {B : Type*} [Bicategory B] {F G : B ⥤ᵖ LocallyDiscrete C}
    (app : ∀ a, (F.obj a).as ⟶ (G.obj a).as)
    (nat : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ app b = app a ≫ (G.map f).as) : F ⟶ G where
  app a := (app a).toLoc
  naturality f := ldIso C (nat f)
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- An equivalence of homomorphisms into `LocallyDiscrete C` from natural isomorphisms. -/
def ldEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ LocallyDiscrete C)
    (e : ∀ a, (F.obj a).as ≅ (G.obj a).as)
    (nat : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ (e b).hom = (e a).hom ≫ (G.map f).as) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := ldTrans (fun a => (e a).hom) nat)
    (g := ldTrans (fun a => (e a).inv) fun {a b} f => by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← nat f, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])
    (Pseudofunctor.StrongTrans.isoMk (fun a => ldIso C (e a).hom_inv_id.symm)
      fun _ => Subsingleton.elim _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun a => ldIso C (e a).inv_hom_id)
      fun _ => Subsingleton.elim _ _)

variable (C)

/-- Tensor and associator `α` of `LocallyDiscrete C`. -/
def ldS : TensorAssociator (LocallyDiscrete C) :=
  ⟨ldTensor C, ldEquiv _ _ (fun X => α_ X.1.1.as X.1.2.as X.2.as) fun f =>
    associator_naturality f.1.1.as f.1.2.as f.2.as⟩

/-- The pentagonator of `LocallyDiscrete C`, from the pentagon identity of `C`. -/
def ldπ : Pentagonator (ldS C) :=
  ⟨fun A B C D => ldIso _ (by
    change ((α_ A.as B.as C.as).hom ⊗ₘ 𝟙 D.as) ≫ (α_ A.as (B.as ⊗ C.as) D.as).hom ≫
      (𝟙 A.as ⊗ₘ (α_ B.as C.as D.as).hom) =
      (α_ (A.as ⊗ B.as) C.as D.as).hom ≫ (α_ A.as B.as (C.as ⊗ D.as)).hom
    simp), fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- The associahedron axiom holds in `LocallyDiscrete C` (2-cells are unique). -/
theorem ldπ_associahedron : (ldπ C).Associahedron := fun _ _ _ _ _ => Subsingleton.elim _ _

/-- Unit `𝟙_ C` and unitors `λ`, `ρ` of `LocallyDiscrete C`. -/
def ldU : TensorUnit (ldS C) :=
  ⟨⟨𝟙_ C⟩, ldEquiv _ _ (fun X => λ_ X.as) fun f => by
      change (𝟙 (𝟙_ C) ⊗ₘ f.as) ≫ _ = _ ≫ f.as; simp,
    ldEquiv _ _ (fun X => ρ_ X.as) fun f => by
      change (f.as ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _ ≫ f.as; simp⟩

/-- The 2-unitors of `LocallyDiscrete C`, from the triangle identities of `C`. -/
def ldν : TwoUnitors (ldU C) :=
  TwoUnitors.ofInverse (fun A B => ldIso _ (by
      change (α_ (𝟙_ C) A.as B.as).hom ≫ (λ_ (A.as ⊗ B.as)).hom = (λ_ A.as).hom ⊗ₘ 𝟙 B.as
      simp)) (fun _ _ => Subsingleton.elim _ _)
    (fun A B => ldIso _ (by
      change (α_ A.as (𝟙_ C) B.as).hom ≫ (𝟙 A.as ⊗ₘ (λ_ B.as).hom) = (ρ_ A.as).hom ⊗ₘ 𝟙 B.as
      simp)) (fun _ _ => Subsingleton.elim _ _)
    (fun A B => ldIso _ (by
      change (α_ A.as B.as (𝟙_ C)).hom ≫ (𝟙 A.as ⊗ₘ (ρ_ B.as).hom) = (ρ_ (A.as ⊗ B.as)).hom
      simp)) (fun _ _ => Subsingleton.elim _ _)

end LocallyDiscreteModel

section SymmetricModel

open BraidedCategory

variable (C : Type u) [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The braiding `b_{X,Y} = β_{X,Y}` of `LocallyDiscrete C`. -/
def ldβ : Braiding (ldS C) :=
  ldEquiv _ _ (fun X => β_ X.1.as X.2.as) fun f => braiding_naturality f.1.as f.2.as

/-- The symmetric monoidal structure of `LocallyDiscrete C` for a symmetric monoidal
category `C` (braiding `β`, hexagonators from the hexagon identities, syllepsis from
`β_{B,A} = β_{A,B}⁻¹`); every 2-cell axiom holds since 2-cells are unique. -/
def ldSm : SymmetricMonoidalBicategory (ldS C) (ldπ C) (ldπ_associahedron C) (ldU C) (ldν C) where
  braiding := ldβ C
  hexagonators :=
    { hexR := fun A B D => ldIso _ (by
        change (α_ A.as B.as D.as).hom ≫ (β_ A.as (B.as ⊗ D.as)).hom ≫ (α_ B.as D.as A.as).hom =
          ((β_ A.as B.as).hom ⊗ₘ 𝟙 D.as) ≫ (α_ B.as A.as D.as).hom ≫
            (𝟙 B.as ⊗ₘ (β_ A.as D.as).hom)
        simp)
      hexR_naturality := fun _ _ _ => Subsingleton.elim _ _
      hexS := fun A B D => ldIso _ (by
        change (α_ A.as B.as D.as).inv ≫ (β_ (A.as ⊗ B.as) D.as).hom ≫ (α_ D.as A.as B.as).inv =
          (𝟙 A.as ⊗ₘ (β_ B.as D.as).hom) ≫ (α_ A.as D.as B.as).inv ≫
            ((β_ A.as D.as).hom ⊗ₘ 𝟙 B.as)
        simp)
      hexS_naturality := fun _ _ _ => Subsingleton.elim _ _ }
  shuffleOneThree _ _ _ _ := Subsingleton.elim _ _
  shuffleThreeOne _ _ _ _ := Subsingleton.elim _ _
  shuffleTwoTwo _ _ _ _ := Subsingleton.elim _ _
  breenPolytope _ _ _ := Subsingleton.elim _ _
  syllepsis :=
    { app := fun A B => ldIso _ (SymmetricCategory.braiding_swap_eq_inv_braiding B.as A.as)
      naturality := fun _ _ => Subsingleton.elim _ _ }
  compatR _ _ _ := Subsingleton.elim _ _
  compatS _ _ _ := Subsingleton.elim _ _
  symmetric _ _ := Subsingleton.elim _ _

/-- The locally discrete symmetric monoidal bicategory of a symmetric monoidal category,
bundled. -/
abbrev ldBicat : SymmetricMonoidalBicat.{u, u, u} :=
  ⟨LocallyDiscrete C, ldS C, ldπ C, ldπ_associahedron C, ldU C, ⟨ldν C,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩, ldSm C⟩

end SymmetricModel

/-- Small sets (`Type`, with morphisms lifted to `Type 1`) under the cartesian product,
transported along `Type ≌ AsSmall Type`. -/
abbrev SmallTypes : Type 1 := Monoidal.Transported (AsSmall.equiv : Type ≌ AsSmall.{1} Type)

noncomputable instance : SymmetricCategory SmallTypes :=
  SymmetricCategory.ofFullyFaithful (Monoidal.equivalenceTransported _).inverse

/-- `M`: the symmetric monoidal 2-category of sets, functions and equalities, under `×`. -/
noncomputable abbrev setsBicat : SymmetricMonoidalBicat.{1, 1, 1} := ldBicat SmallTypes

/-- Morphisms of `SmallTypes` are functions. -/
theorem smallTypes_hom_ext {X Y : SmallTypes} {f g : X ⟶ Y} (h : ∀ x, f.down x = g.down x) :
    f = g :=
  ULift.ext _ _ (by ext x; exact h x)

/-- A set as an object of `setsBicat`. -/
abbrev st (X : Type) : setsBicat.carrier := ⟨(ULift.up X : AsSmall.{1} Type)⟩

/-- A function of sets as a 1-morphism of `setsBicat`. -/
def fn {X Y : Type} (f : X → Y) : st X ⟶ st Y :=
  (show (st X).as ⟶ (st Y).as from ULift.up (TypeCat.ofHom f)).toLoc

local notation "BW" => FreeMonoidalCategory
local notation "BS" => BinarySentence

/-- The generating object `x` of `monComputad`. -/
abbrev gx : BW PUnit.{2} := .of PUnit.unit

/-- The generating 1-morphisms of `monComputad`: `m : x ⊗ x → x`, `e : 1 → x`. -/
inductive MonGen₁ : BW PUnit.{2} → BW PUnit.{2} → Type 1
  | mul : MonGen₁ (.tensor gx gx) gx
  | one : MonGen₁ .unit gx

/-- The binary sentence `m`. -/
abbrev sm : BS MonGen₁ (.tensor gx gx) gx := .word (.gen .mul)

/-- The binary sentence `e`. -/
abbrev se : BS MonGen₁ .unit gx := .word (.gen .one)

/-- The binary sentence `I_x`. -/
abbrev si : BS MonGen₁ gx gx := .word (.sym (.id gx))

/-- The generating 2-morphisms of `monComputad`: associativity
`m ∘ (m ⊗ I) ⇒ m ∘ (I ⊗ m) ∘ α`, left unit `m ∘ (e ⊗ I) ⇒ ℓ`, right unit `m ∘ (I ⊗ e) ∘ r ⇒ I`. -/
inductive MonGen₂ : {a b : BW PUnit.{2}} → BS MonGen₁ a b → BS MonGen₁ a b → Type 1
  | assoc : MonGen₂ (.comp sm (.tensor sm si))
      (.comp sm (.comp (.tensor si sm) (.word (.sym (.assoc gx gx gx)))))
  | leftUnit : MonGen₂ (.comp sm (.tensor se si)) (.word (.sym (.leftUnitor gx)))
  | rightUnit : MonGen₂ (.comp sm (.comp (.tensor si se) (.word (.sym (.rightUnitor gx))))) si

/-- `G`: the symmetric monoidal 2-computad of a unital associative multiplication (one object,
`m`, `e`, and the associativity and unit 2-morphisms). -/
def monComputad : SymmetricMonoidalComputad.{1} where
  gen₀ := PUnit.{2}
  gen₁ := MonGen₁
  gen₂ := MonGen₂

/-- The value of the generating object, `ℤ`. -/
noncomputable abbrev intObj : monComputad.gen₀ → setsBicat.carrier := fun _ => st ℤ

/-- The value of the generators on `(ℤ, +, 0)`. -/
noncomputable def intHom : {a b : BW PUnit.{2}} → MonGen₁ a b →
    (setsBicat.evalObj intObj a ⟶ setsBicat.evalObj intObj b)
  | _, _, .mul => fn (fun p : ℤ × ℤ => p.1 + p.2)
  | _, _, .one => fn (fun _ : PUnit => (0 : ℤ))

/-- The value of a binary sentence on `(ℤ, +, 0)`. -/
noncomputable abbrev intEval {a b : BW PUnit.{2}} (s : BS MonGen₁ a b) :
    setsBicat.evalObj intObj a ⟶ setsBicat.evalObj intObj b :=
  setsBicat.evalSentence intObj (.canonical setsBicat intObj) intHom s

/-- The value of the generating 2-morphisms: the monoid axioms of `(ℤ, +, 0)`. -/
noncomputable def intHom₂ : {a b : BW PUnit.{2}} → {f g : BS MonGen₁ a b} → MonGen₂ f g →
    (intEval f ⟶ intEval g)
  | _, _, _, _, .assoc =>
    (ldIso _ (smallTypes_hom_ext fun (p : (ℤ × ℤ) × ℤ) => add_assoc p.1.1 p.1.2 p.2)).hom
  | _, _, _, _, .leftUnit =>
    (ldIso _ (smallTypes_hom_ext fun (p : PUnit × ℤ) => zero_add p.2)).hom
  | _, _, _, _, .rightUnit => (ldIso _ (smallTypes_hom_ext fun (p : ℤ) => add_zero p)).hom

/-- The object `res H` of G(M) for `H : F(G) → M` the homomorphism picking the additive monoid
`(ℤ, +, 0)`: `x ↦ ℤ`, `m ↦ +`, `e ↦ 0`, and the three 2-morphisms the equalities
`(a + b) + c = a + (b + c)`, `0 + a = a`, `a + 0 = a`. -/
noncomputable def intShape : monComputad.Shape setsBicat where
  obj := intObj
  hom f := intHom f
  hom₂ e := intHom₂ e

/-- The components `n ↦ 2n` of `doubleHom`. -/
noncomputable def doubleApp (x : monComputad.gen₀) : intShape.obj x ⟶ intShape.obj x :=
  fn (fun n : ℤ => 2 * n)

/-- The squares of `doubleHom`: `2a + 2b = 2(a + b)` and `0 = 2 · 0`. -/
noncomputable def doubleNat : {a b : BW PUnit.{2}} → (f : MonGen₁ a b) →
    (setsBicat.wordApp doubleApp a ≫ intShape.hom f ≅
      intShape.hom f ≫ setsBicat.wordApp doubleApp b)
  | _, _, .mul => ldIso _ (smallTypes_hom_ext fun (p : ℤ × ℤ) => (mul_add 2 p.1 p.2).symm)
  | _, _, .one => ldIso _ (smallTypes_hom_ext fun (_ : PUnit) => (mul_zero (2 : ℤ)).symm)

/-- A 1-morphism of G(M) (`Shape.Hom`): the monoid endomorphism `n ↦ 2n` of `(ℤ, +, 0)`,
components the doubling map and squares the equalities `2a + 2b = 2(a + b)`, `0 = 2 · 0`. -/
noncomputable def doubleHom : intShape.Hom intShape where
  app := doubleApp
  nat f := doubleNat f
  naturality₂ _ := Subsingleton.elim _ _

section ShapeBicategory

open SymmetricMonoidalComputad

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {G : SymmetricMonoidalComputad.{u}}

/-- The identity 1-morphism of G(M), with the squares `ℓ ∘ (rᶜ)⁻¹` of Def. 2.76. -/
def ldIdHom (φ : G.Shape (ldBicat C)) : φ.Hom φ where
  app x := 𝟙 (φ.obj x)
  nat f := whiskerRightIso ((ldBicat C).wordAppId φ.obj _) (φ.hom f) ≪≫
    Bicategory.leftUnitor (φ.hom f) ≪≫ (Bicategory.rightUnitor (φ.hom f)).symm ≪≫
    whiskerLeftIso (φ.hom f) ((ldBicat C).wordAppId φ.obj _).symm
  naturality₂ _ := Subsingleton.elim _ _

/-- The composite 1-morphism of G(M), with the pasted squares `compNat`. -/
def ldCompHom {φ₀ φ₁ φ₂ : G.Shape (ldBicat C)} (ψ : φ₀.Hom φ₁) (ψ' : φ₁.Hom φ₂) :
    φ₀.Hom φ₂ where
  app x := ψ.app x ≫ ψ'.app x
  nat f := (ldBicat C).compNat _ _ ψ.nat ψ'.nat f
  naturality₂ _ := Subsingleton.elim _ _

/-- 2-morphisms of G(M) are unique, `M` being locally discrete. -/
theorem ldHom₂_ext {φ₀ φ₁ : G.Shape (ldBicat C)} {ψ θ : φ₀.Hom φ₁} (η η' : Shape.Hom₂ ψ θ) :
    η = η' := by
  cases η; cases η'; congr; funext x; exact Subsingleton.elim _ _

/-- A 2-morphism of G(M) from its components (naturality is automatic). -/
def ldHom₂ {φ₀ φ₁ : G.Shape (ldBicat C)} {ψ θ : φ₀.Hom φ₁} (app : ∀ x, ψ.app x ⟶ θ.app x) :
    Shape.Hom₂ ψ θ :=
  ⟨app, fun _ => Subsingleton.elim _ _⟩

instance ldHom₂Category (φ₀ φ₁ : G.Shape (ldBicat C)) : Category.{u} (φ₀.Hom φ₁) where
  Hom ψ θ := Shape.Hom₂ ψ θ
  id ψ := ldHom₂ fun x => 𝟙 (ψ.app x)
  comp η η' := ldHom₂ fun x => η.app x ≫ η'.app x
  id_comp _ := ldHom₂_ext _ _
  comp_id _ := ldHom₂_ext _ _
  assoc _ _ _ := ldHom₂_ext _ _

/-- An invertible 2-morphism of G(M) from invertible components. -/
def ldIsoHom₂ {φ₀ φ₁ : G.Shape (ldBicat C)} {ψ θ : φ₀.Hom φ₁} (e : ∀ x, ψ.app x ≅ θ.app x) :
    ψ ≅ θ where
  hom := ldHom₂ fun x => (e x).hom
  inv := ldHom₂ fun x => (e x).inv
  hom_inv_id := ldHom₂_ext _ _
  inv_hom_id := ldHom₂_ext _ _

/-- The bicategory G(M) for `M = ldBicat C` and any computad `G`. -/
instance ldShapeBicategoryInst (G : SymmetricMonoidalComputad.{u}) :
    Bicategory.{u, u} (G.Shape (ldBicat C)) where
  Hom φ₀ φ₁ := φ₀.Hom φ₁
  id φ := ldIdHom φ
  comp ψ ψ' := ldCompHom ψ ψ'
  homCategory φ₀ φ₁ := ldHom₂Category φ₀ φ₁
  whiskerLeft ψ _ _ η := ldHom₂ fun x => ψ.app x ◁ Shape.Hom₂.app η x
  whiskerRight η χ := ldHom₂ fun x => Shape.Hom₂.app η x ▷ χ.app x
  associator ψ ψ' ψ'' := ldIsoHom₂ fun x => Bicategory.associator (ψ.app x) (ψ'.app x) (ψ''.app x)
  leftUnitor ψ := ldIsoHom₂ fun x => Bicategory.leftUnitor (ψ.app x)
  rightUnitor ψ := ldIsoHom₂ fun x => Bicategory.rightUnitor (ψ.app x)
  whiskerLeft_id _ _ := ldHom₂_ext _ _
  whiskerLeft_comp _ _ _ _ _ _ := ldHom₂_ext _ _
  id_whiskerLeft _ := ldHom₂_ext _ _
  comp_whiskerLeft _ _ _ _ _ := ldHom₂_ext _ _
  id_whiskerRight _ _ := ldHom₂_ext _ _
  comp_whiskerRight _ _ _ := ldHom₂_ext _ _
  whiskerRight_id _ := ldHom₂_ext _ _
  whiskerRight_comp _ _ _ := ldHom₂_ext _ _
  whisker_assoc _ _ _ _ _ := ldHom₂_ext _ _
  whisker_exchange _ _ := ldHom₂_ext _ _
  pentagon _ _ _ _ := ldHom₂_ext _ _
  triangle _ _ := ldHom₂_ext _ _

/-- G(M) for `M = ldBicat C` and any computad `G`, with 1- and 2-morphisms the
`Shape.Hom`, `Shape.Hom₂` themselves. -/
def ldShapeBicategory (G : SymmetricMonoidalComputad.{u}) :
    ShapeBicategory G (ldBicat C) where
  homEquiv _ _ := Equiv.refl _
  hom₂Equiv _ _ := Equiv.refl _
  app_id _ := rfl
  nat_id _ _ _ _ := HEq.rfl
  app_comp _ _ := rfl
  nat_comp _ _ _ _ _ := HEq.rfl
  app₂_id _ _ := rfl
  app₂_comp _ _ _ := rfl
  app₂_whiskerLeft _ _ _ _ _ := HEq.rfl
  app₂_whiskerRight _ _ _ := HEq.rfl
  app₂_associator _ _ _ _ := HEq.rfl
  app₂_leftUnitor _ _ := HEq.rfl
  app₂_rightUnitor _ _ := HEq.rfl

end ShapeBicategory

/-- The bicategory G(M) of Def. 2.76 for `G = monComputad` (unital associative multiplication)
and `M` the symmetric monoidal 2-category of sets under `×`: objects the monoids-in-shape such as
`intShape`, 1-morphisms the `Shape.Hom` such as `doubleHom`, 2-morphisms the `Shape.Hom₂`. -/
noncomputable def monSetsShapeBicategory :
    SymmetricMonoidalComputad.ShapeBicategory monComputad setsBicat :=
  ldShapeBicategory monComputad

/-- A 2-morphism of G(M): the identity 2-morphism of the non-identity 1-morphism `doubleHom`
(component the 2-cell `2n = 2n` of `M`). `M` is locally discrete, so every 2-morphism of this
G(M) is an identity; a 2-morphism between distinct 1-morphisms needs non-invertible 2-cells. -/
noncomputable def doubleHom₂ : SymmetricMonoidalComputad.Shape.Hom₂ doubleHom doubleHom :=
  ldHom₂ fun x => 𝟙 (doubleHom.app x)

/-- `doubleHom` is not an identity 1-morphism: its component sends `1` to `2`. -/
theorem doubleApp_ne_id : doubleApp PUnit.unit ≠ 𝟙 (intShape.obj PUnit.unit) := by
  intro h
  have h1 := congrArg (fun f : st ℤ ⟶ st ℤ =>
    ((ULift.down (Discrete.as f) : ℤ ⟶ ℤ) : ℤ → ℤ) 1) h
  change (2 : ℤ) * 1 = 1 at h1
  omega

end QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Cofibrancy
