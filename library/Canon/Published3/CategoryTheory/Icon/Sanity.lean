/-
Tests for icons.
-/
import Canon.Published3.CategoryTheory.Icon
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for icons

* `exists_equiv_oplaxTrans`: icons are the oplax natural transformations whose components are
  identities.
* `exists_equiv_natTrans`: between lax monoidal functors they are the monoidal natural
  transformations, with their vertical and horizontal composition (`value_trans`, `hcomp_app`).
* `exists_icon_iff`: between monoids they are the homomorphisms.
* `hcomp_constant`: the composite of icons between constant functors is the second one.
-/

namespace Published3.IconSanity

open CategoryTheory

section

open Bicategory

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]

/-- The 2-morphisms `f ⟶ g` are the squares with sides `f`, `g` and two identities. -/
def square {x x' y y' : C} (hx : x = x') (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y') :
    (f ⟶ (homCast hx hy).obj g) ≃ (f ≫ eqToHom hy ⟶ eqToHom hx ≫ g) := by
  subst hx hy
  exact (ρ_ f).symm.homCongr (λ_ g).symm

section

variable {x x' y y' z z' : C} {hx : x = x'} {hy : y = y'} {hz : z = z'}

theorem square_naturality {f f₁ : x ⟶ y} {g g₁ : x' ⟶ y'} {η : f ⟶ f₁} {θ : g ⟶ g₁}
    {a : f ⟶ (homCast hx hy).obj g} {a₁ : f₁ ⟶ (homCast hx hy).obj g₁} :
    η ▷ eqToHom hy ≫ square hx hy f₁ g₁ a₁ = square hx hy f g a ≫ eqToHom hx ◁ θ ↔
      η ≫ a₁ = a ≫ (homCast hx hy).map θ := by
  subst hx hy
  change f ⟶ g at a
  change f₁ ⟶ g₁ at a₁
  change η ▷ 𝟙 _ ≫ (ρ_ f₁).hom ≫ a₁ ≫ (λ_ g₁).inv = ((ρ_ f).hom ≫ a ≫ (λ_ g).inv) ≫ 𝟙 _ ◁ θ ↔
    η ≫ a₁ = a ≫ θ
  simp

theorem square_id {f : x ⟶ x} {g : x' ⟶ x'} {η : 𝟙 x ⟶ f} {θ : 𝟙 x' ⟶ g}
    {a : f ⟶ (homCast hx hx).obj g} :
    η ▷ eqToHom hx ≫ square hx hx f g a =
        (λ_ (eqToHom hx)).hom ≫ (ρ_ (eqToHom hx)).inv ≫ eqToHom hx ◁ θ ↔
      η ≫ a = eqToHom (homCast_id hx) ≫ (homCast hx hx).map θ := by
  subst hx
  change f ⟶ g at a
  change η ▷ 𝟙 _ ≫ (ρ_ f).hom ≫ a ≫ (λ_ g).inv = (λ_ (𝟙 _)).hom ≫ (ρ_ (𝟙 _)).inv ≫ 𝟙 _ ◁ θ ↔
    η ≫ a = 𝟙 _ ≫ θ
  simp [unitors_equal, Iso.eq_comp_inv]

theorem square_comp {f₁ : x ⟶ y} {f₂ : y ⟶ z} {f : x ⟶ z} {g₁ : x' ⟶ y'}
    {g₂ : y' ⟶ z'} {g : x' ⟶ z'} {η : f₁ ≫ f₂ ⟶ f} {θ : g₁ ≫ g₂ ⟶ g}
    {a₁ : f₁ ⟶ (homCast hx hy).obj g₁} {a₂ : f₂ ⟶ (homCast hy hz).obj g₂}
    {a : f ⟶ (homCast hx hz).obj g} :
    η ▷ eqToHom hz ≫ square hx hz f g a = (α_ _ _ _).hom ≫ f₁ ◁ square hy hz f₂ g₂ a₂ ≫
        (α_ _ _ _).inv ≫ square hx hy f₁ g₁ a₁ ▷ g₂ ≫ (α_ _ _ _).hom ≫ eqToHom hx ◁ θ ↔
      η ≫ a = (a₁ ▷ f₂ ≫ _ ◁ a₂) ≫ eqToHom (homCast_comp hx hy hz _ _) ≫
        (homCast hx hz).map θ := by
  subst hx hy hz
  change f ⟶ g at a
  change f₁ ⟶ g₁ at a₁
  change f₂ ⟶ g₂ at a₂
  change η ▷ 𝟙 _ ≫ (ρ_ f).hom ≫ a ≫ (λ_ g).inv = _ ≫ f₁ ◁ ((ρ_ f₂).hom ≫ a₂ ≫ (λ_ g₂).inv) ≫
      _ ≫ ((ρ_ f₁).hom ≫ a₁ ≫ (λ_ g₁).inv) ▷ g₂ ≫ _ ≫ 𝟙 _ ◁ θ ↔
    η ≫ a = (a₁ ▷ f₂ ≫ g₁ ◁ a₂) ≫ 𝟙 _ ≫ θ
  rw [← cancel_mono (λ_ g).inv]
  simp [← whisker_exchange_assoc]

end

/-- Icons are the oplax natural transformations whose components are identities. -/
theorem exists_equiv_oplaxTrans (F G : B ⥤ᴸ C) (h : ∀ a, F.obj a = G.obj a) :
    ∃ e : Icon F G ≃ {t : Lax.OplaxTrans F G // t.app = fun a => eqToHom (h a)},
      ∀ (α : Icon F G) {a b : B} (f : a ⟶ b),
        (e α).1.naturality f ≍ square (h a) (h b) _ _ (α.app f) := by
  refine ⟨.ofBijective (fun α => ⟨⟨fun a => eqToHom (h a),
    fun f => square (h _) (h _) _ _ (α.app f), fun η => square_naturality.2 (α.naturality η),
    fun a => square_id.2 (α.mapId_app a), fun f g => square_comp.2 (α.mapComp_app f g)⟩, rfl⟩)
    ⟨fun α β hαβ => ?_, fun ⟨⟨ta, tn, h₁, h₂, h₃⟩, ht⟩ => ?_⟩, fun _ _ _ _ => HEq.rfl⟩
  · ext a b f : 4
    exact (square _ _ _ _).injective
      (congrFun (congrFun (congrFun
        (eq_of_heq (Lax.OplaxTrans.mk.inj (Subtype.ext_iff.1 hαβ)).2) a) b) f)
  · obtain rfl : ta = _ := ht
    refine ⟨⟨h, fun f => (square _ _ _ _).symm (tn f), fun η => square_naturality.1 ?_,
      fun a => square_id.1 ?_, fun f g => square_comp.1 ?_⟩, ?_⟩
    · simpa using h₁ η
    · simpa using h₂ a
    · simpa using h₃ f g
    · simp

end

section

open MonoidalCategory Functor.LaxMonoidal Bicategory

variable {C D E : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* E] [MonoidalCategory E]

/-- A lax monoidal functor as a lax functor between bicategories with one object. -/
def singleObj (F : C ⥤ D) [F.LaxMonoidal] : MonoidalSingleObj C ⥤ᴸ MonoidalSingleObj D where
  obj _ := .star D
  map X := F.obj X
  map₂ f := F.map f
  map₂_id := F.map_id
  map₂_comp := F.map_comp
  mapId _ := ε F
  mapComp X Y := μ F X Y
  mapComp_naturality_left f Y := (μ_natural_left F f Y).symm
  mapComp_naturality_right X _ _ f := (μ_natural_right F X f).symm
  map₂_associator X Y Z := associativity F X Y Z
  map₂_leftUnitor X := (left_unitality_inv F X).symm
  map₂_rightUnitor X := (right_unitality_inv F X).symm

/-- The value of an icon between lax monoidal functors at an object. -/
def value {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (α : Icon (singleObj F) (singleObj G))
    (X : C) : F.obj X ⟶ G.obj X :=
  α.app (a := .star C) (b := .star C) X

/-- Icons between lax monoidal functors are monoidal natural transformations. -/
theorem exists_equiv_natTrans (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] :
    ∃ e : Icon (singleObj F) (singleObj G) ≃ {τ : F ⟶ G // NatTrans.IsMonoidal τ},
      ∀ α X, (e α).1.app X = value α X := by
  refine ⟨⟨fun α => ⟨⟨value α, fun {X Y} f => α.naturality (a := .star C) (b := .star C) f⟩,
    ⟨(α.mapId_app (.star C)).trans (Category.id_comp _), fun X Y => ?_⟩⟩,
    fun ⟨τ, h⟩ => ⟨fun _ => rfl, fun X => τ.app X, fun f => τ.naturality f,
      fun _ => h.unit.trans (Category.id_comp _).symm, fun X Y => ?_⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  · refine (α.mapComp_app (a := .star C) (b := .star C) (c := .star C) X Y).trans ?_
    change (value α X ▷ F.obj Y ≫ G.obj X ◁ value α Y) ≫ 𝟙 _ ≫ μ G X Y = _
    rw [Category.id_comp, ← MonoidalCategory.tensorHom_def]
  · change μ F X Y ≫ τ.app (X ⊗ Y) = (τ.app X ▷ F.obj Y ≫ G.obj X ◁ τ.app Y) ≫ 𝟙 _ ≫ μ G X Y
    rw [h.tensor, MonoidalCategory.tensorHom_def, Category.id_comp]

/-- Vertical composition is that of monoidal natural transformations. -/
theorem value_trans {F G H : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
    (α : Icon (singleObj F) (singleObj G)) (β : Icon (singleObj G) (singleObj H)) (X : C) :
    value (α.trans β) X = value α X ≫ value β X :=
  congrArg (value α X ≫ ·) (Category.comp_id _)

/-- The identity icon is the identity transformation. -/
theorem value_refl (F : C ⥤ D) [F.LaxMonoidal] (X : C) :
    value (.refl (singleObj F)) X = 𝟙 (F.obj X) :=
  rfl

/-- Horizontal composition is that of natural transformations. -/
theorem hcomp_app {F F' : C ⥤ D} {G G' : D ⥤ E} [F.LaxMonoidal] [F'.LaxMonoidal] [G.LaxMonoidal]
    [G'.LaxMonoidal] (α : Icon (singleObj F) (singleObj F')) (β : Icon (singleObj G) (singleObj G'))
    (X : C) : (α.hcomp β).app (a := .star C) (b := .star C) X =
      G.map (value α X) ≫ value β (F'.obj X) := by
  change (G.map (value α X) ≫ 𝟙 _) ≫ value β (F'.obj X) ≫ 𝟙 _ = _
  simp

end

section

open MonoidalCategory

/-- A monoid as a constant lax functor to the monoidal category of sets. -/
def ofMonoid (B : Type*) [Bicategory B] (M : Type) [Monoid M] :
    LaxFunctor B (MonoidalSingleObj Type) where
  obj _ := .star Type
  map _ := M
  map₂ _ := 𝟙 M
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := TypeCat.ofHom fun _ => (1 : M)
  mapComp _ _ := TypeCat.ofHom fun p : M × M => p.1 * p.2
  mapComp_naturality_left _ _ := rfl
  mapComp_naturality_right _ _ _ _ := rfl
  map₂_associator _ _ _ := ConcreteCategory.hom_ext (C := Type) _ _ fun p =>
    mul_assoc p.1.1 p.1.2 p.2
  map₂_leftUnitor _ := ConcreteCategory.hom_ext (C := Type) _ _ fun x => (one_mul x).symm
  map₂_rightUnitor _ := ConcreteCategory.hom_ext (C := Type) _ _ fun x => (mul_one x).symm

/-- The map of an icon between monoids at a 1-morphism. -/
def map {B : Type*} [Bicategory B] {M N : Type} [Monoid M] [Monoid N]
    (α : Icon (ofMonoid B M) (ofMonoid B N)) {a b : B} (f : a ⟶ b) : M → N :=
  ConcreteCategory.hom (C := Type) (X := M) (Y := N) (α.app f)

/-- Icons between monoids are homomorphisms. -/
theorem exists_icon_iff (M N : Type) [Monoid M] [Monoid N] (f : M → N) :
    (∃ α : Icon (ofMonoid (LocallyDiscrete (Discrete Unit)) M) (ofMonoid _ N),
      map α (𝟙 ⟨⟨()⟩⟩) = f) ↔ ∃ φ : M →* N, ⇑φ = f := by
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨⟨⟨map α _, ?_⟩, fun x y => ?_⟩, rfl⟩
    · exact ConcreteCategory.congr_hom (C := Type) (X := Unit) (Y := N) (α.mapId_app ⟨⟨()⟩⟩) ()
    · let p : M × M := (x, y)
      exact ConcreteCategory.congr_hom (C := Type) (X := M × M) (Y := N)
        (α.mapComp_app (𝟙 (⟨⟨()⟩⟩ : LocallyDiscrete (Discrete Unit))) (𝟙 _)) p
  · rintro ⟨φ, rfl⟩
    refine ⟨⟨fun _ => rfl, fun _ => TypeCat.ofHom φ, fun _ => rfl, fun _ => ?_, fun _ _ => ?_⟩, rfl⟩
    · exact ConcreteCategory.hom_ext (C := Type) (X := Unit) (Y := N) _ _ fun _ => map_one φ
    · exact ConcreteCategory.hom_ext (C := Type) (X := (M × M : Type)) (Y := N) _ _ fun p =>
        map_mul φ p.1 p.2

/-- The horizontal composite of two icons between constant functors is the second one. -/
theorem hcomp_constant (M : Type) [Monoid M]
    (α β : Icon (ofMonoid (MonoidalSingleObj Type) M) (ofMonoid _ M)) (X : Type) :
    (α.hcomp β).app (a := .star Type) (b := .star Type) X = β.app (a := .star Type) M := by
  let c : M ⟶ M := β.app (a := .star Type) (b := .star Type) M
  change (𝟙 M ≫ 𝟙 M) ≫ c ≫ 𝟙 M = c
  simp

end

end Published3.IconSanity
