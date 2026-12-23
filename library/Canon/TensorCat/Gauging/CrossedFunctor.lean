/-
The bicategory of braided G-crossed fusion categories.
-/
import Canon.TensorCat.GCrossed
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The bicategory of braided G-crossed fusion categories

A functor of braided `G`-crossed categories is a tensor functor that respects the gradings,
commutes with the actions up to given compatible monoidal isomorphisms and carries crossed
braidings to crossed braidings. A transformation of two such functors is a monoidal natural
transformation compatible with those isomorphisms. For fusion categories these form a
bicategory.

* `TensorCat.BraidedGCrossed.Hom S S'`: a functor of braided `G`-crossed categories.
* `TensorCat.BraidedGCrossed.Hom₂ F F'`: a transformation of two of them.
* `TensorCat.BraidedGCrossedFusion k G`: the bicategory.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' v'' u u' u''

namespace TensorCat

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D} {S'' : BraidedGCrossed k G E}

/-- A functor of braided `G`-crossed categories, from `S` on `C` to `S'` on `D`: a tensor
functor `F : C ⥤ D` that sends objects of degree `g` to objects of degree `g`, with monoidal
isomorphisms `η_g : F T_g ≅ T'_g F` compatible with the isomorphisms `γ_{g,h}` of the two
actions, such that `F` carries `c_{X,Y}` to `c'_{F X, F Y}`, the objects `F (T_g Y)` and
`T'_g (F Y)` being identified by `η_g`.

See more: dgno-braided-fusion-i p.49
See more: standard textbooks
Convention: a 1-morphism of the 2-category need not be an equivalence (those are `BraidedGCrossed.IsEquivalent`); `C` and `D` are any linear monoidal categories with braided `G`-crossed structures, fusion categories being the source's case. -/
structure Hom (S : BraidedGCrossed k G C) (S' : BraidedGCrossed k G D) where
  /-- The underlying functor. -/
  functor : C ⥤ D
  /-- The monoidal structure of the functor. -/
  [monoidal : functor.Monoidal]
  /-- The functor is a tensor functor. -/
  isTensorFunctor : IsTensorFunctor k functor
  /-- The functor respects the gradings. -/
  map_component (g : G) (X : C) (hX : S.grading.component g X) :
    S'.grading.component g (functor.obj X)
  /-- The isomorphism between the two ways of translating by `g` along the functor. -/
  η (g : G) : S.action.F g ⋙ functor ≅ functor ⋙ S'.action.F g
  /-- Each `η g` is an isomorphism of monoidal functors. -/
  η_monoidal (g : G) : NatTrans.IsMonoidal (η g).hom
  /-- The isomorphisms `η` are compatible with the composition isomorphisms of the actions. -/
  η_γ (g h : G) (X : C) :
    (η g).hom.app ((S.action.F h).obj X) ≫ (S'.action.F g).map ((η h).hom.app X) ≫
        (S'.action.γ g h).hom.app (functor.obj X) =
      functor.map ((S.action.γ g h).hom.app X) ≫ (η (g * h)).hom.app X
  /-- The functor carries the crossed braiding to the crossed braiding. -/
  map_braiding (g : G) (X : C) (hX : S.grading.component g X) (Y : C) :
    functor.map (S.braiding g X hX Y).hom ≫ δ functor ((S.action.F g).obj Y) X ≫
        (η g).hom.app Y ▷ functor.obj X =
      δ functor X Y ≫
        (S'.braiding g (functor.obj X) (map_component g X hX) (functor.obj Y)).hom

namespace Hom

/-- The underlying functor of a functor of braided `G`-crossed categories is monoidal. -/
instance monoidalFunctor (F : Hom S S') : F.functor.Monoidal := F.monoidal

instance (F : Hom S S') (g : G) : NatTrans.IsMonoidal (F.η g).hom := F.η_monoidal g

/-- The identity functor of a braided `G`-crossed category. -/
def id (S : BraidedGCrossed k G C) : Hom S S where
  functor := 𝟭 C
  isTensorFunctor :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  map_component _ _ hX := hX
  η g := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  η_monoidal g :=
    { unit := by simp
      tensor := fun X Y => by simp }
  η_γ g h X := by simp
  map_braiding g X hX Y := by simp

/-- The composite of two functors of braided `G`-crossed categories. -/
def comp (F : Hom S S') (F' : Hom S' S'') : Hom S S'' where
  functor := F.functor ⋙ F'.functor
  isTensorFunctor :=
    have := F.isTensorFunctor.1
    have := F'.isTensorFunctor.1
    have := F.isTensorFunctor.2.1
    have := F'.isTensorFunctor.2.1
    have := F.isTensorFunctor.2.2.1
    have := F'.isTensorFunctor.2.2.1
    have := F.isTensorFunctor.2.2.2.1
    have := F'.isTensorFunctor.2.2.2.1
    have := F.isTensorFunctor.2.2.2.2
    have := F'.isTensorFunctor.2.2.2.2
    ⟨inferInstance, inferInstance, inferInstance,
      Limits.comp_preservesFiniteLimits _ _, Limits.comp_preservesFiniteColimits _ _⟩
  map_component g X hX := F'.map_component g _ (F.map_component g X hX)
  η g := NatIso.ofComponents
    (fun X => F'.functor.mapIso ((F.η g).app X) ≪≫ (F'.η g).app (F.functor.obj X))
    (fun {X Y} f => by
      have h₁ := (F.η g).hom.naturality f
      have h₂ := (F'.η g).hom.naturality (F.functor.map f)
      simp only [Functor.comp_map] at h₁ h₂
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
      rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂])
  η_monoidal g :=
    { unit := by
        have h₁ := NatTrans.IsMonoidal.unit (τ := (F.η g).hom)
        have h₂ := NatTrans.IsMonoidal.unit (τ := (F'.η g).hom)
        simp only [comp_ε, Category.assoc, NatIso.ofComponents_hom_app, Iso.trans_hom,
          Functor.mapIso_hom, Iso.app_hom, Functor.comp_map, Functor.map_comp] at h₁ h₂ ⊢
        rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h₁,
          Functor.map_comp_assoc]
        have h₃ := (F'.η g).hom.naturality (ε F.functor)
        simp only [Functor.comp_map] at h₃
        rw [h₃, reassoc_of% h₂]
      tensor := fun X Y => by
        have h₁ := NatTrans.IsMonoidal.tensor (τ := (F.η g).hom) X Y
        have h₂ := NatTrans.IsMonoidal.tensor (τ := (F'.η g).hom) (F.functor.obj X)
          (F.functor.obj Y)
        have h₃ := (F'.η g).hom.naturality (μ F.functor X Y)
        simp only [comp_μ, Category.assoc, NatIso.ofComponents_hom_app, Iso.trans_hom,
          Functor.mapIso_hom, Iso.app_hom, Functor.comp_map, Functor.comp_obj, Functor.map_comp]
          at h₁ h₂ h₃ ⊢
        rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h₁,
          Functor.map_comp_assoc,
          ← μ_natural_assoc, Functor.map_comp_assoc, h₃, reassoc_of% h₂,
          tensorHom_comp_tensorHom_assoc] }
  η_γ g h X := by
    have h₁ := F.η_γ g h X
    have h₂ := F'.η_γ g h (F.functor.obj X)
    have h₃ := (F'.η g).hom.naturality ((F.η h).hom.app X)
    simp only [Functor.comp_map] at h₃
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Category.assoc, Functor.comp_map, Functor.map_comp, Functor.comp_obj]
    rw [← reassoc_of% h₃, h₂, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h₁,
      Functor.map_comp_assoc]
  map_braiding g X hX Y := by
    have h₁ := F.map_braiding g X hX Y
    have h₂ := F'.map_braiding g (F.functor.obj X) (F.map_component g X hX) (F.functor.obj Y)
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Functor.comp_map, Functor.comp_obj, comp_δ, comp_whiskerRight, Category.assoc]
    rw [δ_natural_left_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h₁,
      Functor.map_comp_assoc, h₂]

end Hom

/-- A transformation between two functors of braided `G`-crossed categories: a monoidal natural
transformation `τ : F ⟶ F'` such that `η_g` followed by `T'_g τ` is `τ T_g` followed by `η'_g`.

See more: dgno-braided-fusion-i p.49
See more: standard textbooks -/
@[ext]
structure Hom₂ (F F' : Hom S S') where
  /-- The underlying natural transformation. -/
  app : F.functor ⟶ F'.functor
  /-- It is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal app
  /-- It is compatible with the isomorphisms `η`. -/
  comm (g : G) (X : C) :
    (F.η g).hom.app X ≫ (S'.action.F g).map (app.app X) =
      app.app ((S.action.F g).obj X) ≫ (F'.η g).hom.app X

end BraidedGCrossed

/-- The braided `G`-crossed fusion categories over `k`: a fusion category with a braided
`G`-crossed structure.

See more: egno-tensor-categories p.270
See more: dgno-braided-fusion-i p.49
Convention: the category lives in fixed universes; `G` may be any group and `k` any field, the source having `G` finite and `k` algebraically closed of characteristic zero. -/
structure BraidedGCrossedFusion (k : Type w) [Field k] (G : Type w') [Group G] where
  /-- The underlying type of objects. -/
  carrier : Type u
  /-- The category structure. -/
  [category : Category.{v} carrier]
  /-- The additive structure. -/
  [preadditive : Preadditive carrier]
  /-- The linear structure. -/
  [linear : Linear k carrier]
  /-- The monoidal structure. -/
  [monoidal : MonoidalCategory carrier]
  /-- The category is fusion. -/
  [isFusion : IsFusion k carrier]
  /-- The braided `G`-crossed structure. -/
  crossed : BraidedGCrossed k G carrier

namespace BraidedGCrossedFusion

variable {k : Type w} [Field k] {G : Type w'} [Group G]

/-- The category structure of the underlying category. -/
instance instCategory (X : BraidedGCrossedFusion.{w, w', v, u} k G) : Category.{v} X.carrier :=
  X.category

/-- The additive structure of the underlying category. -/
instance instPreadditive (X : BraidedGCrossedFusion.{w, w', v, u} k G) : Preadditive X.carrier :=
  X.preadditive

/-- The linear structure of the underlying category. -/
instance instLinear (X : BraidedGCrossedFusion.{w, w', v, u} k G) : Linear k X.carrier := X.linear

/-- The monoidal structure of the underlying category. -/
instance instMonoidalCategory (X : BraidedGCrossedFusion.{w, w', v, u} k G) :
    MonoidalCategory X.carrier := X.monoidal

/-- The underlying category is fusion. -/
instance instIsFusion (X : BraidedGCrossedFusion.{w, w', v, u} k G) : IsFusion k X.carrier :=
  X.isFusion

instance : CategoryStruct (BraidedGCrossedFusion.{w, w', v, u} k G) where
  Hom X Y := BraidedGCrossed.Hom X.crossed Y.crossed
  id X := BraidedGCrossed.Hom.id X.crossed
  comp F F' := F.comp F'

instance homCategory (X Y : BraidedGCrossedFusion.{w, w', v, u} k G) : Category (X ⟶ Y) where
  Hom F F' := BraidedGCrossed.Hom₂ F F'
  id F := ⟨𝟙 F.functor, inferInstance, fun g A => by simp⟩
  comp τ τ' := ⟨τ.app ≫ τ'.app,
    have := τ.isMonoidal
    have := τ'.isMonoidal
    inferInstance,
    fun g A => by
      simp only [NatTrans.comp_app, Functor.map_comp, reassoc_of% τ.comm g A, Category.assoc]
      rw [τ'.comm g A]⟩

variable {X Y Z : BraidedGCrossedFusion.{w, w', v, u} k G}

@[ext]
theorem hom₂_ext {F F' : X ⟶ Y} {τ τ' : F ⟶ F'} (h : τ.app = τ'.app) : τ = τ' :=
  BraidedGCrossed.Hom₂.ext h

@[simp]
theorem id₂_app (F : X ⟶ Y) : (𝟙 F : F ⟶ F).app = 𝟙 F.functor := rfl

@[simp]
theorem comp₂_app {F F' F'' : X ⟶ Y} (τ : F ⟶ F') (τ' : F' ⟶ F'') :
    (τ ≫ τ').app = τ.app ≫ τ'.app := rfl

@[simp]
theorem comp_η_app {A B C : BraidedGCrossedFusion.{w, w', v, u} k G} (F : A ⟶ B) (F' : B ⟶ C)
    (g : G) (a : A.carrier) :
    ((F ≫ F').η g).hom.app a =
      F'.functor.map ((F.η g).hom.app a) ≫ (F'.η g).hom.app (F.functor.obj a) := rfl

@[simp]
theorem id_η_app (A : BraidedGCrossedFusion.{w, w', v, u} k G) (g : G) (a : A.carrier) :
    ((𝟙 A : A ⟶ A).η g).hom.app a = 𝟙 ((A.crossed.action.F g).obj a) :=
  Category.id_comp _

/-- The bicategory of braided `G`-crossed fusion categories: its 1-morphisms are the functors of
braided `G`-crossed categories, composed as functors, and its 2-morphisms are their
transformations, composed and whiskered as natural transformations; the associators and unitors
are those of functors.

See more: dgno-braided-fusion-i p.49 -/
instance bicategory : Bicategory (BraidedGCrossedFusion.{w, w', v, u} k G) where
  whiskerLeft {A B C} F {F₁ F₂} (τ : BraidedGCrossed.Hom₂ F₁ F₂) :=
    show BraidedGCrossed.Hom₂ (F ≫ F₁) (F ≫ F₂) from
    { app := Functor.whiskerLeft F.functor τ.app
      isMonoidal :=
        have := τ.isMonoidal
        inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft F.functor τ.app))
      comm := fun g a => by
        have h₁ := τ.app.naturality ((F.η g).hom.app a)
        have h₂ := τ.comm g (F.functor.obj a)
        change (F₁.functor.map ((F.η g).hom.app a) ≫ (F₁.η g).hom.app (F.functor.obj a)) ≫
            (C.crossed.action.F g).map (τ.app.app (F.functor.obj a)) =
          τ.app.app (F.functor.obj ((A.crossed.action.F g).obj a)) ≫
            F₂.functor.map ((F.η g).hom.app a) ≫ (F₂.η g).hom.app (F.functor.obj a)
        simp only [Functor.comp_obj] at h₁
        rw [Category.assoc, h₂, reassoc_of% h₁] }
  whiskerRight {A B C F₁ F₂} (τ : BraidedGCrossed.Hom₂ F₁ F₂) F :=
    show BraidedGCrossed.Hom₂ (F₁ ≫ F) (F₂ ≫ F) from
    { app := Functor.whiskerRight τ.app F.functor
      isMonoidal :=
        have := τ.isMonoidal
        inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight τ.app F.functor))
      comm := fun g a => by
        have h₁ := (F.η g).hom.naturality (τ.app.app a)
        have h₂ := τ.comm g a
        change (F.functor.map ((F₁.η g).hom.app a) ≫ (F.η g).hom.app (F₁.functor.obj a)) ≫
            (C.crossed.action.F g).map (F.functor.map (τ.app.app a)) =
          F.functor.map (τ.app.app ((A.crossed.action.F g).obj a)) ≫
            F.functor.map ((F₂.η g).hom.app a) ≫ (F.η g).hom.app (F₂.functor.obj a)
        simp only [Functor.comp_map] at h₁
        rw [Category.assoc, ← h₁, ← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc] }
  associator F F' F'' :=
    { hom := BraidedGCrossed.Hom₂.mk (F := (F ≫ F') ≫ F'') (F' := F ≫ F' ≫ F'')
        (Functor.associator F.functor F'.functor F''.functor).hom
        (inferInstanceAs (NatTrans.IsMonoidal
          (Functor.associator F.functor F'.functor F''.functor).hom))
        (fun g a => by simp [CategoryStruct.comp, BraidedGCrossed.Hom.comp])
      inv := BraidedGCrossed.Hom₂.mk (F := F ≫ F' ≫ F'') (F' := (F ≫ F') ≫ F'')
        (Functor.associator F.functor F'.functor F''.functor).inv
        (inferInstanceAs (NatTrans.IsMonoidal
          (Functor.associator F.functor F'.functor F''.functor).inv))
        (fun g a => by simp [CategoryStruct.comp, BraidedGCrossed.Hom.comp])
      hom_inv_id := hom₂_ext (Functor.associator _ _ _).hom_inv_id
      inv_hom_id := hom₂_ext (Functor.associator _ _ _).inv_hom_id }
  leftUnitor F :=
    { hom := BraidedGCrossed.Hom₂.mk (F := 𝟙 _ ≫ F) (F' := F) (Functor.leftUnitor F.functor).hom
        (inferInstanceAs (NatTrans.IsMonoidal (Functor.leftUnitor F.functor).hom))
        (fun g a => by simp [CategoryStruct.id, CategoryStruct.comp, BraidedGCrossed.Hom.comp,
          BraidedGCrossed.Hom.id])
      inv := BraidedGCrossed.Hom₂.mk (F := F) (F' := 𝟙 _ ≫ F) (Functor.leftUnitor F.functor).inv
        (inferInstanceAs (NatTrans.IsMonoidal (Functor.leftUnitor F.functor).inv))
        (fun g a => by simp [CategoryStruct.id, CategoryStruct.comp, BraidedGCrossed.Hom.comp,
          BraidedGCrossed.Hom.id])
      hom_inv_id := hom₂_ext (Functor.leftUnitor _).hom_inv_id
      inv_hom_id := hom₂_ext (Functor.leftUnitor _).inv_hom_id }
  rightUnitor {A B} F :=
    { hom := BraidedGCrossed.Hom₂.mk (F := F ≫ 𝟙 B) (F' := F) (Functor.rightUnitor F.functor).hom
        (inferInstanceAs (NatTrans.IsMonoidal (Functor.rightUnitor F.functor).hom))
        (fun g a => by
          rw [comp_η_app, id_η_app]
          change ((F.η g).hom.app a ≫ 𝟙 _) ≫ (B.crossed.action.F g).map (𝟙 _) = 𝟙 _ ≫ _
          simp)
      inv := BraidedGCrossed.Hom₂.mk (F := F) (F' := F ≫ 𝟙 B) (Functor.rightUnitor F.functor).inv
        (inferInstanceAs (NatTrans.IsMonoidal (Functor.rightUnitor F.functor).inv))
        (fun g a => by
          rw [comp_η_app, id_η_app]
          change (F.η g).hom.app a ≫ (B.crossed.action.F g).map (𝟙 _) =
            𝟙 _ ≫ (F.η g).hom.app a ≫ 𝟙 _
          simp)
      hom_inv_id := hom₂_ext (Functor.rightUnitor _).hom_inv_id
      inv_hom_id := hom₂_ext (Functor.rightUnitor _).inv_hom_id }
  whiskerLeft_id F F' := hom₂_ext (Functor.whiskerLeft_id' _)
  whiskerLeft_comp F _ _ _ τ τ' := hom₂_ext (Functor.whiskerLeft_comp _ _ _)
  id_whiskerLeft τ := hom₂_ext (NatTrans.ext (funext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm))
  comp_whiskerLeft F F' _ _ τ := hom₂_ext (NatTrans.ext (funext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm))
  id_whiskerRight F F' := hom₂_ext (Functor.whiskerRight_id' _)
  comp_whiskerRight τ τ' F := hom₂_ext (Functor.whiskerRight_comp _ _ _)
  whiskerRight_id τ := hom₂_ext (NatTrans.ext (funext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm))
  whiskerRight_comp τ F F' := hom₂_ext (NatTrans.ext (funext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm))
  whisker_assoc F _ _ τ F' := hom₂_ext (NatTrans.ext (funext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm))
  whisker_exchange {_ _ _} F F' H H' τ τ' := hom₂_ext (NatTrans.ext (funext fun _ =>
    ((BraidedGCrossed.Hom₂.app τ').naturality _).symm))
  pentagon F F' F'' F''' := hom₂_ext (Functor.pentagon _ _ _ _)
  triangle F F' := hom₂_ext (Functor.triangle _ _)

end BraidedGCrossedFusion

end TensorCat
