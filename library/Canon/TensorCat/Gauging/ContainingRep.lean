/-
The bicategory of braided fusion categories containing the representations of a group.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Functor
import Canon.RepresentationTheory.FiniteDimensional.RepSubcategory
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Braided fusion categories containing the representations of a group

A braided fusion category containing `Rep(G)` is a braided fusion category `D` with a fully
faithful braided tensor functor `Rep(G) ⥤ D`. A functor of two of them is a braided tensor
functor with a monoidal isomorphism between the two embeddings, and a transformation is a
monoidal natural transformation compatible with these isomorphisms.

* `TensorCat.BraidedFusionContainingRep k G`: the bicategory.
* `TensorCat.BraidedFusionContainingRep.Hom`, `TensorCat.BraidedFusionContainingRep.Hom₂`: its
  1-morphisms and 2-morphisms.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace TensorCat

/-- A braided fusion category containing `Rep(G)`: a braided fusion category `D` over `k` with
a braided tensor functor from the finite dimensional representations of `G` to `D` that is
fully faithful.

See more: dgno-braided-fusion-i p.47
See more: dgno-braided-fusion-i p.49
Convention: the category lives in fixed universes; `G` may be any group and `k` any field, the source having `G` finite and `k` algebraically closed of characteristic zero. -/
structure BraidedFusionContainingRep (k : Type w) [Field k] (G : Type w) [Group G] where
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
  /-- The braiding. -/
  [braiding : BraidedCategory carrier]
  /-- The category is fusion. -/
  [isFusion : IsFusion k carrier]
  /-- The embedding of the representations. -/
  embedding : Rep.FinDim k G ⥤ carrier
  /-- The embedding is braided monoidal. -/
  [embeddingBraided : embedding.Braided]
  /-- The embedding is a tensor functor. -/
  embedding_isTensorFunctor : IsTensorFunctor k embedding
  /-- The embedding is full. -/
  embedding_full : embedding.Full
  /-- The embedding is faithful. -/
  embedding_faithful : embedding.Faithful

namespace BraidedFusionContainingRep

variable {k : Type w} [Field k] {G : Type w} [Group G]

/-- The category structure of the underlying category. -/
instance instCategory (X : BraidedFusionContainingRep.{w, v, u} k G) : Category.{v} X.carrier :=
  X.category

/-- The additive structure of the underlying category. -/
instance instPreadditive (X : BraidedFusionContainingRep.{w, v, u} k G) : Preadditive X.carrier :=
  X.preadditive

/-- The linear structure of the underlying category. -/
instance instLinear (X : BraidedFusionContainingRep.{w, v, u} k G) : Linear k X.carrier :=
  X.linear

/-- The monoidal structure of the underlying category. -/
instance instMonoidalCategory (X : BraidedFusionContainingRep.{w, v, u} k G) :
    MonoidalCategory X.carrier := X.monoidal

/-- The braiding of the underlying category. -/
instance instBraidedCategory (X : BraidedFusionContainingRep.{w, v, u} k G) :
    BraidedCategory X.carrier := X.braiding

/-- The underlying category is fusion. -/
instance instIsFusion (X : BraidedFusionContainingRep.{w, v, u} k G) : IsFusion k X.carrier :=
  X.isFusion

/-- The embedding of the representations is braided monoidal. -/
instance instEmbeddingBraided (X : BraidedFusionContainingRep.{w, v, u} k G) :
    X.embedding.Braided := X.embeddingBraided

/-- The tensor product of the underlying fusion category is additive in each variable. -/
instance monoidalPreadditive (X : BraidedFusionContainingRep.{w, v, u} k G) :
    MonoidalPreadditive X.carrier :=
  IsMultitensor.monoidalPreadditiveB (k := k)

/-- The tensor product of the underlying fusion category is linear in each variable. -/
instance monoidalLinear (X : BraidedFusionContainingRep.{w, v, u} k G) :
    MonoidalLinear k X.carrier :=
  IsMultitensor.monoidalLinear

/-- The underlying fusion category, being abelian, is idempotent complete. -/
instance isIdempotentComplete (X : BraidedFusionContainingRep.{w, v, u} k G) :
    IsIdempotentComplete X.carrier := by
  obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := X.carrier)
  exact Idempotents.isIdempotentComplete_of_abelian X.carrier

/-- A functor of braided fusion categories containing `Rep(G)`: a braided tensor functor `F`
with a monoidal isomorphism between the first embedding followed by `F` and the second
embedding.

See more: dgno-braided-fusion-i p.49
See more: standard textbooks
Convention: the monoidal isomorphism of the two embeddings is part of the functor and transformations respect it, as for categories under `Rep(G)`; were it only required to exist, the categories of functors would differ from those of braided `G`-crossed categories. -/
structure Hom (X Y : BraidedFusionContainingRep.{w, v, u} k G) where
  /-- The underlying functor. -/
  functor : X.carrier ⥤ Y.carrier
  /-- The functor is braided monoidal. -/
  [braided : functor.Braided]
  /-- The functor is a tensor functor. -/
  isTensorFunctor : IsTensorFunctor k functor
  /-- The isomorphism of the embeddings. -/
  compIso : X.embedding ⋙ functor ≅ Y.embedding
  /-- The isomorphism of the embeddings is monoidal. -/
  compIso_monoidal : NatTrans.IsMonoidal compIso.hom

/-- The underlying functor of a functor of braided fusion categories containing `Rep(G)` is
braided monoidal. -/
instance Hom.instBraided {X Y : BraidedFusionContainingRep.{w, v, u} k G} (F : Hom X Y) :
    F.functor.Braided := F.braided

/-- A transformation of two functors of braided fusion categories containing `Rep(G)`: a
monoidal natural transformation compatible with the isomorphisms of the embeddings.

See more: dgno-braided-fusion-i p.49
See more: standard textbooks -/
@[ext]
structure Hom₂ {X Y : BraidedFusionContainingRep.{w, v, u} k G} (F F' : Hom X Y) where
  /-- The underlying natural transformation. -/
  app : F.functor ⟶ F'.functor
  /-- It is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal app
  /-- It is compatible with the isomorphisms of the embeddings. -/
  comm (V : Rep.FinDim k G) :
    app.app (X.embedding.obj V) ≫ F'.compIso.hom.app V = F.compIso.hom.app V

/-- The identity functor. -/
def idHom (X : BraidedFusionContainingRep.{w, v, u} k G) : Hom X X where
  functor := 𝟭 X.carrier
  isTensorFunctor :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  compIso := Functor.rightUnitor X.embedding
  compIso_monoidal := inferInstance

/-- The composite of two functors. -/
def compHom {X Y Z : BraidedFusionContainingRep.{w, v, u} k G} (F : Hom X Y) (F' : Hom Y Z) :
    Hom X Z where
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
  compIso := NatIso.ofComponents
    (fun V => F'.functor.mapIso (F.compIso.app V) ≪≫ F'.compIso.app V)
    (fun {V W} f => by
      have h₁ := F.compIso.hom.naturality f
      have h₂ := F'.compIso.hom.naturality f
      simp only [Functor.comp_map] at h₁ h₂
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
      rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂])
  compIso_monoidal :=
    have := F.compIso_monoidal
    have := F'.compIso_monoidal
    { unit := by
        have h₁ := NatTrans.IsMonoidal.unit (τ := F.compIso.hom)
        have h₂ := NatTrans.IsMonoidal.unit (τ := F'.compIso.hom)
        simp only [comp_ε, Category.assoc, NatIso.ofComponents_hom_app, Iso.trans_hom,
          Functor.mapIso_hom, Iso.app_hom, Functor.comp_map, Functor.comp_obj] at h₁ h₂ ⊢
        rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h₁, h₂]
      tensor := fun V W => by
        have h₁ := NatTrans.IsMonoidal.tensor (τ := F.compIso.hom) V W
        have h₂ := NatTrans.IsMonoidal.tensor (τ := F'.compIso.hom) V W
        simp only [comp_μ, Category.assoc, NatIso.ofComponents_hom_app, Iso.trans_hom,
          Functor.mapIso_hom, Iso.app_hom, Functor.comp_map, Functor.comp_obj] at h₁ h₂ ⊢
        rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h₁,
          Functor.map_comp_assoc, ← μ_natural_assoc, h₂, tensorHom_comp_tensorHom_assoc] }

instance : CategoryStruct (BraidedFusionContainingRep.{w, v, u} k G) where
  Hom X Y := Hom X Y
  id X := idHom X
  comp F F' := compHom F F'

variable {X Y : BraidedFusionContainingRep.{w, v, u} k G}

instance homCategory (X Y : BraidedFusionContainingRep.{w, v, u} k G) : Category (X ⟶ Y) where
  Hom F F' := Hom₂ F F'
  id F := ⟨𝟙 F.functor, inferInstance, fun V => by simp⟩
  comp τ τ' := ⟨τ.app ≫ τ'.app,
    have := τ.isMonoidal
    have := τ'.isMonoidal
    inferInstance,
    fun V => by rw [NatTrans.comp_app, Category.assoc, τ'.comm, τ.comm]⟩

@[ext]
theorem hom₂_ext {F F' : X ⟶ Y} {τ τ' : F ⟶ F'} (h : τ.app = τ'.app) : τ = τ' :=
  Hom₂.ext h

@[simp]
theorem id₂_app (F : X ⟶ Y) : (𝟙 F : F ⟶ F).app = 𝟙 F.functor := rfl

@[simp]
theorem comp₂_app {F F' F'' : X ⟶ Y} (τ : F ⟶ F') (τ' : F' ⟶ F'') :
    (τ ≫ τ').app = τ.app ≫ τ'.app := rfl

/-- The bicategory of braided fusion categories containing `Rep(G)`: its 1-morphisms are their
functors, composed as functors with the isomorphisms of the embeddings composed accordingly,
and its 2-morphisms are their transformations, composed and whiskered as natural
transformations; the associators and unitors are those of functors.

See more: dgno-braided-fusion-i p.49 -/
instance bicategory : Bicategory (BraidedFusionContainingRep.{w, v, u} k G) where
  whiskerLeft {A B C} F {F₁ F₂} (τ : Hom₂ F₁ F₂) :=
    show Hom₂ (F ≫ F₁) (F ≫ F₂) from
    { app := Functor.whiskerLeft F.functor τ.app
      isMonoidal :=
        have := τ.isMonoidal
        inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft F.functor τ.app))
      comm := fun V => by
        have h₁ := τ.app.naturality (F.compIso.hom.app V)
        change τ.app.app (F.functor.obj (_)) ≫
            F₂.functor.map (F.compIso.hom.app V) ≫ F₂.compIso.hom.app V =
          F₁.functor.map (F.compIso.hom.app V) ≫ F₁.compIso.hom.app V
        simp only [Functor.comp_obj] at h₁
        rw [← reassoc_of% h₁, τ.comm] }
  whiskerRight {_ _ _ F₁ F₂} (τ : Hom₂ F₁ F₂) F :=
    show Hom₂ (F₁ ≫ F) (F₂ ≫ F) from
    { app := Functor.whiskerRight τ.app F.functor
      isMonoidal :=
        have := τ.isMonoidal
        inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight τ.app F.functor))
      comm := fun V => by
        change F.functor.map (τ.app.app (_)) ≫
            F.functor.map (F₂.compIso.hom.app V) ≫ F.compIso.hom.app V =
          F.functor.map (F₁.compIso.hom.app V) ≫ F.compIso.hom.app V
        rw [← Functor.map_comp_assoc, τ.comm] }
  associator F F' F'' :=
    { hom := Hom₂.mk (F := (F ≫ F') ≫ F'') (F' := F ≫ F' ≫ F'') (Functor.associator F.functor F'.functor F''.functor).hom
        (inferInstanceAs (NatTrans.IsMonoidal
          (Functor.associator F.functor F'.functor F''.functor).hom))
        (fun V => by simp [CategoryStruct.comp, compHom])
      inv := Hom₂.mk (F := F ≫ F' ≫ F'') (F' := (F ≫ F') ≫ F'') (Functor.associator F.functor F'.functor F''.functor).inv
        (inferInstanceAs (NatTrans.IsMonoidal
          (Functor.associator F.functor F'.functor F''.functor).inv))
        (fun V => by simp [CategoryStruct.comp, compHom])
      hom_inv_id := hom₂_ext (Functor.associator _ _ _).hom_inv_id
      inv_hom_id := hom₂_ext (Functor.associator _ _ _).inv_hom_id }
  leftUnitor F :=
    { hom := Hom₂.mk (F := 𝟙 _ ≫ F) (F' := F) (Functor.leftUnitor F.functor).hom
        (inferInstanceAs (NatTrans.IsMonoidal (Functor.leftUnitor F.functor).hom))
        (fun V => by simp [CategoryStruct.id, CategoryStruct.comp, compHom, idHom])
      inv := Hom₂.mk (F := F) (F' := 𝟙 _ ≫ F) (Functor.leftUnitor F.functor).inv
        (inferInstanceAs (NatTrans.IsMonoidal (Functor.leftUnitor F.functor).inv))
        (fun V => by simp [CategoryStruct.id, CategoryStruct.comp, compHom, idHom])
      hom_inv_id := hom₂_ext (Functor.leftUnitor _).hom_inv_id
      inv_hom_id := hom₂_ext (Functor.leftUnitor _).inv_hom_id }
  rightUnitor {A B} F :=
    { hom := Hom₂.mk (F := F ≫ 𝟙 B) (F' := F) (Functor.rightUnitor F.functor).hom
        (inferInstanceAs (NatTrans.IsMonoidal (Functor.rightUnitor F.functor).hom))
        (fun V => by
          change 𝟙 _ ≫ F.compIso.hom.app V = F.compIso.hom.app V ≫ 𝟙 _
          simp)
      inv := Hom₂.mk (F := F) (F' := F ≫ 𝟙 B) (Functor.rightUnitor F.functor).inv
        (inferInstanceAs (NatTrans.IsMonoidal (Functor.rightUnitor F.functor).inv))
        (fun V => by
          change 𝟙 _ ≫ F.compIso.hom.app V ≫ 𝟙 _ = F.compIso.hom.app V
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
    ((Hom₂.app τ').naturality _).symm))
  pentagon F F' F'' F''' := hom₂_ext (Functor.pentagon _ _ _ _)
  triangle F F' := hom₂_ext (Functor.triangle _ _)

end BraidedFusionContainingRep

end TensorCat
