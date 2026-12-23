/-
Identities and composites of bimodule functors, and the category of bimodule functors
between two bimodule categories.
-/
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.TensorCat.BimoduleFunctor

/-!
# The category of bimodule functors

Bimodule functors between two `C`–`D`-bimodule categories form a category whose morphisms
are the bimodule transformations. Bimodule functors compose, and composition is functorial
in both variables and associative and unital up to isomorphisms with identity components.

* `TensorCat.BimoduleFunctor.id`, `TensorCat.BimoduleFunctor.comp`: the identity bimodule
  functor and the composite of two bimodule functors, with the identity and the composite
  lineators.
* `TensorCat.BimoduleFunctor.category`: the category of bimodule functors from `M` to `N`.
* `TensorCat.BimoduleFunctor.whiskerLeft`, `TensorCat.BimoduleFunctor.whiskerRight`,
  `TensorCat.BimoduleFunctor.associator`, `TensorCat.BimoduleFunctor.leftUnitor`,
  `TensorCat.BimoduleFunctor.rightUnitor`: the data of a bicategory.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace BimoduleFunctor

variable {k : Type w} [Field k]
variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N P : Type u}
  [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
  [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory C D P]

variable (k C D M) in
/-- The identity bimodule functor: the identity functor with identity lineators. -/
def id : BimoduleFunctor k C D M M where
  toFunctor := 𝟭 M
  leftLinear := leftLinearId
  rightLinear := rightLinearId
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  middle c m d := by
    simp [δₗ_leftLinearId, δᵣ_rightLinearId]

/-- The composite of two bimodule functors, with the composite lineators. -/
def comp (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P) :
    BimoduleFunctor k C D M P where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  leftLinear := leftLinearComp F.toFunctor G.toFunctor
  rightLinear := rightLinearComp F.toFunctor G.toFunctor
  isRightExactLinear := by
    obtain ⟨hF₁, hF₂, hF₃⟩ := F.isRightExactLinear
    obtain ⟨hG₁, hG₂, hG₃⟩ := G.isRightExactLinear
    exact ⟨inferInstance, inferInstance, Limits.comp_preservesFiniteColimits _ _⟩
  middle := middle_comp F.toFunctor G.toFunctor F.middle G.middle

end BimoduleFunctor

section TransformationLemmas

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u} [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]
variable {F G H : M ⥤ N} [F.LeftLinear C] [F.RightLinear D] [G.LeftLinear C] [G.RightLinear D]
  [H.LeftLinear C] [H.RightLinear D]

/-- The identity transformation of a functor is a bimodule transformation. -/
theorem isBimoduleTransformation_id : IsBimoduleTransformation C D (𝟙 F) := by
  constructor <;> intros <;> simp

/-- Bimodule transformations are closed under vertical composition. -/
theorem IsBimoduleTransformation.comp {η : F ⟶ G} {θ : G ⟶ H}
    (hη : IsBimoduleTransformation C D η) (hθ : IsBimoduleTransformation C D θ) :
    IsBimoduleTransformation C D (η ≫ θ) := by
  constructor
  · intro c m
    simp only [NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [← Category.assoc, hη.1, Category.assoc, hθ.1]
  · intro m d
    simp only [NatTrans.comp_app, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [← Category.assoc, hη.2, Category.assoc, hθ.2]

end TransformationLemmas

namespace BimoduleFunctor

variable {k : Type w} [Field k]
variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u}
  [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]

/-- Bimodule functors from `M` to `N` form a category: a morphism is a bimodule
transformation between the underlying functors, composed as natural transformations. -/
instance category : Category (BimoduleFunctor k C D M N) where
  Hom F G := {η : F.toFunctor ⟶ G.toFunctor // IsBimoduleTransformation C D η}
  id F := ⟨𝟙 F.toFunctor, isBimoduleTransformation_id⟩
  comp η θ := ⟨η.1 ≫ θ.1, η.2.comp θ.2⟩

/-- Two morphisms of bimodule functors are equal when their underlying natural
transformations are equal. -/
@[ext]
theorem hom_ext {F G : BimoduleFunctor k C D M N} {η θ : F ⟶ G} (h : η.1 = θ.1) : η = θ :=
  Subtype.ext h

@[simp]
theorem id_val_app (F : BimoduleFunctor k C D M N) (m : M) :
    (𝟙 F : F ⟶ F).1.app m = 𝟙 (F.toFunctor.obj m) :=
  rfl

@[simp]
theorem comp_val_app {F G H : BimoduleFunctor k C D M N} (η : F ⟶ G) (θ : G ⟶ H) (m : M) :
    (η ≫ θ).1.app m = η.1.app m ≫ θ.1.app m :=
  rfl

end BimoduleFunctor

namespace BimoduleFunctor

variable {k : Type w} [Field k]
variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N P Q : Type u}
  [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
  [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory C D P]
  [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction C Q] [MonoidalRightAction D Q] [BimoduleCategory C D Q]

theorem id_toFunctor : (id k C D M).toFunctor = 𝟭 M :=
  rfl

theorem comp_toFunctor (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor :=
  rfl

@[simp]
theorem id_obj (m : M) : (id k C D M).toFunctor.obj m = m :=
  rfl

@[simp]
theorem id_map {m m' : M} (f : m ⟶ m') : (id k C D M).toFunctor.map f = f :=
  rfl

@[simp]
theorem comp_obj (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P) (m : M) :
    (F.comp G).toFunctor.obj m = G.toFunctor.obj (F.toFunctor.obj m) :=
  rfl

@[simp]
theorem comp_map (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P) {m m' : M}
    (f : m ⟶ m') : (F.comp G).toFunctor.map f = G.toFunctor.map (F.toFunctor.map f) :=
  rfl

@[simp]
theorem δₗ_id (c : C) (m : M) : δₗ (id k C D M).toFunctor c m = 𝟙 (c ⊙ₗ m) :=
  rfl

@[simp]
theorem δᵣ_id (m : M) (d : D) : δᵣ (id k C D M).toFunctor m d = 𝟙 (m ⊙ᵣ d) :=
  rfl

@[simp]
theorem δₗ_comp (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P) (c : C)
    (m : M) :
    δₗ (F.comp G).toFunctor c m =
      G.toFunctor.map (δₗ F.toFunctor c m) ≫ δₗ G.toFunctor c (F.toFunctor.obj m) :=
  rfl

@[simp]
theorem δᵣ_comp (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P) (m : M)
    (d : D) :
    δᵣ (F.comp G).toFunctor m d =
      G.toFunctor.map (δᵣ F.toFunctor m d) ≫ δᵣ G.toFunctor (F.toFunctor.obj m) d :=
  rfl

/-- Whiskering a bimodule transformation on the left by a bimodule functor. -/
def whiskerLeft (F : BimoduleFunctor k C D M N) {G H : BimoduleFunctor k C D N P}
    (η : G ⟶ H) : F.comp G ⟶ F.comp H :=
  ⟨Functor.whiskerLeft F.toFunctor η.1, by
    constructor
    · intro c m
      have h := η.2.1 c (F.toFunctor.obj m)
      simp only [δₗ_comp, comp_obj, Category.assoc, Functor.whiskerLeft_app]
      rw [h, ← NatTrans.naturality_assoc]
    · intro m d
      have h := η.2.2 (F.toFunctor.obj m) d
      simp only [δᵣ_comp, comp_obj, Category.assoc, Functor.whiskerLeft_app]
      rw [h, ← NatTrans.naturality_assoc]⟩

/-- Whiskering a bimodule transformation on the right by a bimodule functor. -/
def whiskerRight {F G : BimoduleFunctor k C D M N} (η : F ⟶ G)
    (H : BimoduleFunctor k C D N P) : F.comp H ⟶ G.comp H :=
  ⟨Functor.whiskerRight η.1 H.toFunctor, by
    constructor
    · intro c m
      have h := η.2.1 c m
      simp only [δₗ_comp, comp_obj, Category.assoc, Functor.whiskerRight_app]
      rw [← δₗ_naturality_right, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]
    · intro m d
      have h := η.2.2 m d
      simp only [δᵣ_comp, comp_obj, Category.assoc, Functor.whiskerRight_app]
      rw [← δᵣ_naturality_left, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]⟩

@[simp]
theorem whiskerLeft_val_app (F : BimoduleFunctor k C D M N) {G H : BimoduleFunctor k C D N P}
    (η : G ⟶ H) (m : M) : (F.whiskerLeft η).1.app m = η.1.app (F.toFunctor.obj m) :=
  rfl

@[simp]
theorem whiskerRight_val_app {F G : BimoduleFunctor k C D M N} (η : F ⟶ G)
    (H : BimoduleFunctor k C D N P) (m : M) :
    (whiskerRight η H).1.app m = H.toFunctor.map (η.1.app m) :=
  rfl

/-- The associator of bimodule functors: its underlying transformation is the associator
of functors, whose components are identities. -/
def associator (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P)
    (H : BimoduleFunctor k C D P Q) : (F.comp G).comp H ≅ F.comp (G.comp H) where
  hom := ⟨(Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom, by
    constructor <;> intros <;> simp [δₗ_comp, δᵣ_comp, comp_obj, comp_map]⟩
  inv := ⟨(Functor.associator F.toFunctor G.toFunctor H.toFunctor).inv, by
    constructor <;> intros <;> simp [δₗ_comp, δᵣ_comp, comp_obj, comp_map]⟩
  hom_inv_id := hom_ext (Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom_inv_id
  inv_hom_id := hom_ext (Functor.associator F.toFunctor G.toFunctor H.toFunctor).inv_hom_id

/-- The left unitor of bimodule functors, with identity components. -/
def leftUnitor (F : BimoduleFunctor k C D M N) : (id k C D M).comp F ≅ F where
  hom := ⟨(Functor.leftUnitor F.toFunctor).hom, by
    constructor <;> intros <;> simp [δₗ_comp, δᵣ_comp, δₗ_id, δᵣ_id, comp_obj, id_obj]⟩
  inv := ⟨(Functor.leftUnitor F.toFunctor).inv, by
    constructor <;> intros <;> simp [δₗ_comp, δᵣ_comp, δₗ_id, δᵣ_id, comp_obj, id_obj]⟩
  hom_inv_id := hom_ext (Functor.leftUnitor F.toFunctor).hom_inv_id
  inv_hom_id := hom_ext (Functor.leftUnitor F.toFunctor).inv_hom_id

/-- The right unitor of bimodule functors, with identity components. -/
def rightUnitor (F : BimoduleFunctor k C D M N) : F.comp (id k C D N) ≅ F where
  hom := ⟨(Functor.rightUnitor F.toFunctor).hom, by
    constructor <;> intros <;>
      simp [δₗ_comp, δᵣ_comp, δₗ_id, δᵣ_id, comp_obj, id_obj, id_map]⟩
  inv := ⟨(Functor.rightUnitor F.toFunctor).inv, by
    constructor <;> intros <;>
      simp [δₗ_comp, δᵣ_comp, δₗ_id, δᵣ_id, comp_obj, id_obj, id_map]⟩
  hom_inv_id := hom_ext (Functor.rightUnitor F.toFunctor).hom_inv_id
  inv_hom_id := hom_ext (Functor.rightUnitor F.toFunctor).inv_hom_id

@[simp]
theorem associator_hom_val_app (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P)
    (H : BimoduleFunctor k C D P Q) (m : M) :
    (associator F G H).hom.1.app m =
      𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj m))) :=
  rfl

@[simp]
theorem associator_inv_val_app (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P)
    (H : BimoduleFunctor k C D P Q) (m : M) :
    (associator F G H).inv.1.app m =
      𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj m))) :=
  rfl

@[simp]
theorem leftUnitor_hom_val_app (F : BimoduleFunctor k C D M N) (m : M) :
    (leftUnitor F).hom.1.app m = 𝟙 (F.toFunctor.obj m) :=
  rfl

@[simp]
theorem leftUnitor_inv_val_app (F : BimoduleFunctor k C D M N) (m : M) :
    (leftUnitor F).inv.1.app m = 𝟙 (F.toFunctor.obj m) :=
  rfl

@[simp]
theorem rightUnitor_hom_val_app (F : BimoduleFunctor k C D M N) (m : M) :
    (rightUnitor F).hom.1.app m = 𝟙 (F.toFunctor.obj m) :=
  rfl

@[simp]
theorem rightUnitor_inv_val_app (F : BimoduleFunctor k C D M N) (m : M) :
    (rightUnitor F).inv.1.app m = 𝟙 (F.toFunctor.obj m) :=
  rfl

end BimoduleFunctor
end TensorCat
