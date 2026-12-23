import Canon.PrTensor.Presentation.Proofs.Model.CollageIcon
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Morphisms of levels and icons between them

A morphism of level diagrams of coded presentable categories consists of a morphism of collages at
every subset and of invertible comparisons of products and unit cells respecting the structure; a
2-morphism is a family of icons commuting with the comparisons. Restriction is strict.

## Main definitions

* `BraidedDualizability.TensModel.LevelHom`: morphisms of level diagrams.
* `BraidedDualizability.TensModel.LevelHom.Icon`: their 2-morphisms.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

set_option genSizeOf false in
set_option genInjectivity false in
/-- A morphism of level diagrams. -/
structure LevelHom (L L' : LevelData k m P) where
  /-- The morphism of collages at a subset. -/
  hom : ∀ S : Fin m → Bool, CollageHom (L.collage S) (L'.collage S)
  /-- The comparison of products. -/
  ν : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h),
    L'.times s h (((hom T).app i j h).obj X) (((hom U).app i j h).obj Y) ≅
      ((hom W).app i j h).obj (L.times s h X Y)
  /-- The comparison of unit cells. -/
  oneIso : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {i j : P} (h : i ≤ j),
    (L'.one hS).cell i j h ≅ ((hom S).app i j h).obj ((L.one hS).cell i j h)
  /-- The comparison of products is natural. -/
  ν_naturality : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j)
    {X X' : (L.collage T).Cell i j h} (f : X ⟶ X') {Y Y' : (L.collage U).Cell i j h} (g : Y ⟶ Y'),
    (L'.prod s).map h (((hom T).app i j h).map f) (((hom U).app i j h).map g) ≫
        (ν s h X' Y').hom =
      (ν s h X Y).hom ≫ ((hom W).app i j h).map ((L.prod s).map h f g)
  /-- The comparison of products commutes with composition. -/
  ν_comp : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h)
    (X' : (L.collage T).Cell j l h') (Y' : (L.collage U).Cell j l h'),
    ((L'.prod s).interchange h h' _ _ _ _).hom ≫
        (L'.prod s).map (h.trans h') ((hom T).μ h h' X X').hom ((hom U).μ h h' Y Y').hom ≫
          (ν s (h.trans h') _ _).hom =
      (L'.collage W).mulHom h h' (ν s h X Y).hom (ν s h' X' Y').hom ≫
        ((hom W).μ h h' _ _).hom ≫
          ((hom W).app i l (h.trans h')).map ((L.prod s).interchange h h' X Y X' Y').hom
  /-- The comparison of products respects units. -/
  ν_unit : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) (i : P),
    ((L'.prod s).unitIso i).hom ≫ (L'.prod s).map le_rfl ((hom T).ε i).hom ((hom U).ε i).hom ≫
        (ν s le_rfl _ _).hom =
      ((hom W).ε i).hom ≫ ((hom W).app i i le_rfl).map ((L.prod s).unitIso i).hom
  /-- The comparison of unit cells commutes with composition. -/
  oneIso_comp : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    ((L'.one hS).compIso h h').hom ≫ (oneIso hS (h.trans h')).hom =
      (L'.collage S).mulHom h h' (oneIso hS h).hom (oneIso hS h').hom ≫
        ((hom S).μ h h' _ _).hom ≫
          ((hom S).app i l (h.trans h')).map ((L.one hS).compIso h h').hom
  /-- The comparison of unit cells respects units. -/
  oneIso_unit : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) (i : P),
    ((L'.one hS).unitIso i).hom ≫ (oneIso hS le_rfl).hom =
      ((hom S).ε i).hom ≫ ((hom S).app i i le_rfl).map ((L.one hS).unitIso i).hom
  /-- The comparisons respect associativity. -/
  ν_α : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W)
    (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W) {i j : P} (h : i ≤ j)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h) (Z : (L.collage V).Cell i j h),
    (L'.prod h₂).map h (ν h₁ h X Y).hom (𝟙 _) ≫ (ν h₂ h _ Z).hom ≫
        ((hom W).app i j h).map (L.α h₁ h₂ h₃ h₄ h X Y Z).hom =
      (L'.α h₁ h₂ h₃ h₄ h _ _ _).hom ≫ (L'.prod h₄).map h (𝟙 _) (ν h₃ h Y Z).hom ≫
        (ν h₄ h X _).hom
  /-- The comparisons respect symmetry. -/
  ν_σ : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W) {i j : P}
    (h : i ≤ j) (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h),
    (ν h₁ h X Y).hom ≫ ((hom W).app i j h).map (L.σ h₁ h₂ h X Y).hom =
      (L'.σ h₁ h₂ h _ _).hom ≫ (ν h₂ h Y X).hom
  /-- The comparisons respect units. -/
  ν_υ : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S) {i j : P}
    (h : i ≤ j) (X : (L.collage S).Cell i j h),
    (L'.prod h₁).map h (oneIso hE h).hom (𝟙 _) ≫ (ν h₁ h _ X).hom ≫
        ((hom S).app i j h).map (L.υ hE h₁ h X).hom =
      (L'.υ hE h₁ h _).hom

namespace LevelHom

variable {L L' L'' : LevelData k m P}

/-- An icon between morphisms of level diagrams. -/
@[ext]
structure Icon (F G : LevelHom L L') where
  /-- The icon at a subset. -/
  app : ∀ S, F.hom S ⟶ G.hom S
  /-- It commutes with the comparisons of products. -/
  ν_comm : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h),
    (F.ν s h X Y).hom ≫ ((app W).app i j h).app (L.times s h X Y) =
      (L'.prod s).map h (((app T).app i j h).app X) (((app U).app i j h).app Y) ≫
        (G.ν s h X Y).hom
  /-- It commutes with the comparisons of unit cells. -/
  oneIso_comm : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {i j : P} (h : i ≤ j),
    (F.oneIso hS h).hom ≫ ((app S).app i j h).app ((L.one hS).cell i j h) =
      (G.oneIso hS h).hom

/-- The identity icon of a morphism of levels. -/
def Icon.id (F : LevelHom L L') : Icon F F :=
  { app := fun S ↦ 𝟙 (F.hom S)
    ν_comm := fun {T U W} s {i j} h X Y ↦ by
      change _ ≫ 𝟙 _ = (L'.prod s).map h (𝟙 _) (𝟙 _) ≫ _
      rw [CollageProduct.map_id, Category.id_comp, Category.comp_id]
    oneIso_comm := fun {S} hS {i j} h ↦ Category.comp_id _ }

/-- The composite of two icons between morphisms of levels. -/
def Icon.comp {F G H : LevelHom L L'} (η : Icon F G) (θ : Icon G H) : Icon F H :=
  { app := fun S ↦ η.app S ≫ θ.app S
    ν_comm := fun {T U W} s {i j} h X Y ↦ by
      change _ ≫ _ ≫ _ = (L'.prod s).map h (_ ≫ _) (_ ≫ _) ≫ _
      rw [reassoc_of% (η.ν_comm s h X Y), θ.ν_comm, ← CollageProduct.map_comp, Category.assoc]
    oneIso_comm := fun {S} hS {i j} h ↦ by
      change _ ≫ _ ≫ _ = _
      rw [reassoc_of% (η.oneIso_comm hS h), θ.oneIso_comm] }

instance : Category (LevelHom L L') where
  Hom := Icon
  id := Icon.id
  comp := Icon.comp
  id_comp η := Icon.ext (funext fun S ↦ Category.id_comp (η.app S))
  comp_id η := Icon.ext (funext fun S ↦ Category.comp_id (η.app S))
  assoc η θ ζ := Icon.ext (funext fun S ↦ Category.assoc (η.app S) (θ.app S) (ζ.app S))

@[ext]
theorem hom_ext {F G : LevelHom L L'} {η θ : F ⟶ G} (h : ∀ S, η.app S = θ.app S) : η = θ :=
  Icon.ext (funext h)

variable (L) in
/-- The identity morphism. -/
def id : LevelHom L L where
  hom S := CollageHom.id (L.collage S)
  ν _ _ _ _ _ _ := Iso.refl _
  oneIso _ _ _ _ := Iso.refl _
  ν_naturality _ _ _ _ _ _ _ _ _ _ := by simp [CollageHom.id]
  ν_comp _ _ _ _ _ _ _ _ _ _ := by simp [CollageHom.id]
  ν_unit _ _ := by simp [CollageHom.id]
  oneIso_comp _ _ _ _ _ := by simp [CollageHom.id]
  oneIso_unit _ _ := by simp [CollageHom.id]
  ν_α _ _ _ _ _ _ _ _ _ _ := by simp [CollageHom.id]
  ν_σ _ _ _ _ _ _ _ := by simp [CollageHom.id]
  ν_υ _ _ _ _ _ _ := by simp [CollageHom.id]

/-- Restriction along a map of subsets and a monotone map of points. -/
def pullback (F : LevelHom L L') (φ : ColourMap m' m) (f : Q →o P) :
    LevelHom (L.pullback φ f) (L'.pullback φ f) where
  hom S := (F.hom (φ.toFun S)).restrict f
  ν s _ _ h := F.ν (φ.map_sum s) (f.monotone h)
  oneIso hS _ _ h := F.oneIso (φ.map_empty hS) (f.monotone h)
  ν_naturality s _ _ h := F.ν_naturality (φ.map_sum s) (f.monotone h)
  ν_comp s _ _ _ h h' := F.ν_comp (φ.map_sum s) (f.monotone h) (f.monotone h')
  ν_unit s i := F.ν_unit (φ.map_sum s) (f i)
  oneIso_comp hS _ _ _ h h' := F.oneIso_comp (φ.map_empty hS) (f.monotone h) (f.monotone h')
  oneIso_unit hS i := F.oneIso_unit (φ.map_empty hS) (f i)
  ν_α h₁ h₂ h₃ h₄ _ _ h := F.ν_α (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃) (φ.map_sum h₄)
    (f.monotone h)
  ν_σ h₁ h₂ _ _ h := F.ν_σ (φ.map_sum h₁) (φ.map_sum h₂) (f.monotone h)
  ν_υ hE h₁ _ _ h := F.ν_υ (φ.map_empty hE) (φ.map_sum h₁) (f.monotone h)

/-- Restriction of icons, as a functor. -/
def pullbackFunctor (φ : ColourMap m' m) (f : Q →o P) :
    LevelHom L L' ⥤ LevelHom (L.pullback φ f) (L'.pullback φ f) where
  obj F := F.pullback φ f
  map η :=
    { app := fun S ↦ (CollageHom.restrictFunctor f).map (η.app (φ.toFun S))
      ν_comm := fun {_ _ _} s {_ _} h ↦ η.ν_comm (φ.map_sum s) (f.monotone h)
      oneIso_comm := fun {_} hS {_ _} h ↦ η.oneIso_comm (φ.map_empty hS) (f.monotone h) }

/-- The composite of two morphisms, the first applied first. -/
def comp (F : LevelHom L L') (G : LevelHom L' L'') : LevelHom L L'' where
  hom S := (F.hom S).comp (G.hom S)
  ν {_ _ W} s {i j} h X Y := G.ν s h _ _ ≪≫ ((G.hom W).app i j h).mapIso (F.ν s h X Y)
  oneIso {S} hS {i j} h := G.oneIso hS h ≪≫ ((G.hom S).app i j h).mapIso (F.oneIso hS h)
  ν_naturality {T U W} s {i j} h {X X'} f {Y Y'} g := by
    change (L''.prod s).map h (((G.hom T).app i j h).map _) (((G.hom U).app i j h).map _) ≫
      _ ≫ ((G.hom W).app i j h).map _ = (_ ≫ ((G.hom W).app i j h).map _) ≫
        ((G.hom W).app i j h).map _
    rw [reassoc_of% (G.ν_naturality s h _ _), ← Functor.map_comp, F.ν_naturality,
      Functor.map_comp, Category.assoc]
  ν_comp {T U W} s {i j l} h h' X Y X' Y' := by
    change ((L''.prod s).interchange h h' _ _ _ _).hom ≫
        (L''.prod s).map (h.trans h')
          (((G.hom T).μ h h' _ _).hom ≫
            ((G.hom T).app i l (h.trans h')).map ((F.hom T).μ h h' X X').hom)
          (((G.hom U).μ h h' _ _).hom ≫
            ((G.hom U).app i l (h.trans h')).map ((F.hom U).μ h h' Y Y').hom) ≫
        (G.ν s (h.trans h') _ _).hom ≫ ((G.hom W).app i l (h.trans h')).map _ =
      (L''.collage W).mulHom h h' ((G.ν s h _ _).hom ≫ ((G.hom W).app i j h).map _)
          ((G.ν s h' _ _).hom ≫ ((G.hom W).app j l h').map _) ≫
        (((G.hom W).μ h h' _ _).hom ≫ ((G.hom W).app i l (h.trans h')).map _) ≫
          ((G.hom W).app i l (h.trans h')).map (((F.hom W).app i l (h.trans h')).map _)
    rw [← CollageProduct.map_comp, Category.assoc, reassoc_of% (G.ν_naturality s (h.trans h') _ _),
      reassoc_of% (G.ν_comp s h h' _ _ _ _), ← Functor.map_comp, ← Functor.map_comp,
      F.ν_comp s h h' X Y X' Y', Functor.map_comp, Functor.map_comp,
      ← (L''.collage W).mulHom_comp, Category.assoc, Category.assoc,
      (G.hom W).μ_naturality_assoc]
  ν_unit {T U W} s i := by
    change ((L''.prod s).unitIso i).hom ≫ (L''.prod s).map le_rfl
      (((G.hom T).ε i).hom ≫ ((G.hom T).app i i le_rfl).map ((F.hom T).ε i).hom)
      (((G.hom U).ε i).hom ≫ ((G.hom U).app i i le_rfl).map ((F.hom U).ε i).hom) ≫
        (G.ν s le_rfl _ _).hom ≫ ((G.hom W).app i i le_rfl).map _ =
      (((G.hom W).ε i).hom ≫ ((G.hom W).app i i le_rfl).map _) ≫
        ((G.hom W).app i i le_rfl).map (((F.hom W).app i i le_rfl).map _)
    rw [← CollageProduct.map_comp, Category.assoc, reassoc_of% (G.ν_naturality s le_rfl _ _),
      reassoc_of% (G.ν_unit s i), ← Functor.map_comp, ← Functor.map_comp, F.ν_unit,
      Functor.map_comp, Category.assoc]
  oneIso_comp {S} hS {i j l} h h' := by
    change _ ≫ (G.oneIso hS (h.trans h')).hom ≫
        ((G.hom S).app i l (h.trans h')).map (F.oneIso hS (h.trans h')).hom =
      (L''.collage S).mulHom h h' (_ ≫ ((G.hom S).app i j h).map _)
          (_ ≫ ((G.hom S).app j l h').map _) ≫
        (_ ≫ ((G.hom S).app i l (h.trans h')).map _) ≫
          ((G.hom S).app i l (h.trans h')).map _
    rw [reassoc_of% (G.oneIso_comp hS h h'), ← Functor.map_comp, F.oneIso_comp, Functor.map_comp,
      Functor.map_comp, ← (L''.collage S).mulHom_comp, Category.assoc, Category.assoc,
      (G.hom S).μ_naturality_assoc]
  oneIso_unit {S} hS i := by
    change _ ≫ (G.oneIso hS le_rfl).hom ≫ ((G.hom S).app i i le_rfl).map (F.oneIso hS le_rfl).hom =
      (_ ≫ ((G.hom S).app i i le_rfl).map ((F.hom S).ε i).hom) ≫ ((G.hom S).app i i le_rfl).map _
    rw [reassoc_of% (G.oneIso_unit hS i), Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      F.oneIso_unit]
  ν_α {T U V TU UV W} h₁ h₂ h₃ h₄ {i j} h X Y Z := by
    change (L''.prod h₂).map h ((G.ν h₁ h _ _).hom ≫ ((G.hom TU).app i j h).map _) (𝟙 _) ≫
        ((G.ν h₂ h _ _).hom ≫ ((G.hom W).app i j h).map _) ≫
          ((G.hom W).app i j h).map (((F.hom W).app i j h).map _) =
      (L''.α h₁ h₂ h₃ h₄ h _ _ _).hom ≫
        (L''.prod h₄).map h (𝟙 _) ((G.ν h₃ h _ _).hom ≫ ((G.hom UV).app i j h).map _) ≫
          (G.ν h₄ h _ _).hom ≫ ((G.hom W).app i j h).map _
    have p : (L''.prod h₂).map h ((G.ν h₁ h (((F.hom T).app i j h).obj X)
        (((F.hom U).app i j h).obj Y)).hom ≫ ((G.hom TU).app i j h).map (F.ν h₁ h X Y).hom)
          (𝟙 (((G.hom V).app i j h).obj (((F.hom V).app i j h).obj Z))) =
        (L''.prod h₂).map h (G.ν h₁ h _ _).hom (𝟙 _) ≫ (L''.prod h₂).map h
          (((G.hom TU).app i j h).map (F.ν h₁ h X Y).hom) (((G.hom V).app i j h).map (𝟙 _)) := by
      rw [CollageProduct.map_comp]; simp
    have q : (L''.prod h₄).map h (𝟙 (((G.hom T).app i j h).obj (((F.hom T).app i j h).obj X)))
        ((G.ν h₃ h (((F.hom U).app i j h).obj Y) (((F.hom V).app i j h).obj Z)).hom ≫
          ((G.hom UV).app i j h).map (F.ν h₃ h Y Z).hom) =
        (L''.prod h₄).map h (𝟙 _) (G.ν h₃ h _ _).hom ≫ (L''.prod h₄).map h
          (((G.hom T).app i j h).map (𝟙 _)) (((G.hom UV).app i j h).map (F.ν h₃ h Y Z).hom) := by
      rw [CollageProduct.map_comp]; simp
    rw [p, q]
    simp only [Category.assoc]
    rw [reassoc_of% (G.ν_naturality h₂ h _ _), reassoc_of% (G.ν_naturality h₄ h _ _),
      ← Functor.map_comp, ← Functor.map_comp, F.ν_α h₁ h₂ h₃ h₄ h X Y Z, Functor.map_comp,
      reassoc_of% (G.ν_α h₁ h₂ h₃ h₄ h _ _ _), ← Functor.map_comp]
  ν_σ {T U W} h₁ h₂ {i j} h X Y := by
    change ((G.ν h₁ h _ _).hom ≫ ((G.hom W).app i j h).map (F.ν h₁ h X Y).hom) ≫
        ((G.hom W).app i j h).map (((F.hom W).app i j h).map _) =
      (L''.σ h₁ h₂ h (((G.hom T).app i j h).obj (((F.hom T).app i j h).obj X))
          (((G.hom U).app i j h).obj (((F.hom U).app i j h).obj Y))).hom ≫
        (G.ν h₂ h _ _).hom ≫ ((G.hom W).app i j h).map (F.ν h₂ h Y X).hom
    rw [Category.assoc, ← Functor.map_comp, F.ν_σ, Functor.map_comp,
      reassoc_of% (G.ν_σ h₁ h₂ h _ _)]
  ν_υ {E S} hE h₁ {i j} h X := by
    change (L''.prod h₁).map h ((G.oneIso hE h).hom ≫ ((G.hom E).app i j h).map _) (𝟙 _) ≫
        ((G.ν h₁ h _ _).hom ≫ ((G.hom S).app i j h).map _) ≫
          ((G.hom S).app i j h).map (((F.hom S).app i j h).map _) = _
    have p : (L''.prod h₁).map h ((G.oneIso hE h).hom ≫
        ((G.hom E).app i j h).map (F.oneIso hE h).hom)
          (𝟙 (((G.hom S).app i j h).obj (((F.hom S).app i j h).obj X))) =
        (L''.prod h₁).map h (G.oneIso hE h).hom (𝟙 _) ≫ (L''.prod h₁).map h
          (((G.hom E).app i j h).map (F.oneIso hE h).hom) (((G.hom S).app i j h).map (𝟙 _)) := by
      rw [CollageProduct.map_comp]; simp
    rw [p]
    simp only [Category.assoc]
    rw [reassoc_of% (G.ν_naturality h₁ h _ _), ← Functor.map_comp, ← Functor.map_comp,
      F.ν_υ hE h₁ h X, G.ν_υ hE h₁ h _]
    rfl

/-- Horizontal composition of icons. -/
def hcomp {F F' : LevelHom L L'} {G G' : LevelHom L' L''} (η : F ⟶ F') (θ : G ⟶ G') :
    F.comp G ⟶ F'.comp G' where
  app S := CollageHom.hcomp (η.app S) (θ.app S)
  ν_comm {T U W} s {i j} h X Y := by
    change ((G.ν s h _ _).hom ≫ ((G.hom W).app i j h).map _) ≫
        ((θ.app W).app i j h).app _ ≫ ((G'.hom W).app i j h).map _ =
      (L''.prod s).map h (_ ≫ ((G'.hom T).app i j h).map _) (_ ≫ ((G'.hom U).app i j h).map _) ≫
        (G'.ν s h _ _).hom ≫ ((G'.hom W).app i j h).map _
    rw [← CollageProduct.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% (G'.ν_naturality s h _ _),
      ← reassoc_of% (θ.ν_comm s h _ _), ← Functor.map_comp, ← η.ν_comm, Functor.map_comp,
      ← NatTrans.naturality_assoc]
  oneIso_comm {S} hS {i j} h := by
    change ((G.oneIso hS h).hom ≫ ((G.hom S).app i j h).map _) ≫
        ((θ.app S).app i j h).app _ ≫ ((G'.hom S).app i j h).map _ =
      (G'.oneIso hS h).hom ≫ ((G'.hom S).app i j h).map _
    rw [Category.assoc, NatTrans.naturality_assoc, reassoc_of% (θ.oneIso_comm hS h),
      ← Functor.map_comp, η.oneIso_comm]

/-- Morphisms of level diagrams with equal ends and equal data are equal. -/
theorem heq_of_data {M M' : LevelData k m P} (e : L = M) (e' : L' = M') {F : LevelHom L L'}
    {G : LevelHom M M'} (hom : ∀ S, HEq (F.hom S) (G.hom S))
    (ν : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j),
      HEq (F.ν s h) (G.ν s h))
    (one : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {i j : P} (h : i ≤ j),
      HEq (F.oneIso hS h) (G.oneIso hS h)) : HEq F G := by
  subst e e'
  obtain ⟨Fh, Fν, Fo⟩ := F
  obtain ⟨Gh, Gν, Go⟩ := G
  obtain rfl : Fh = Gh := funext fun S ↦ eq_of_heq (hom S)
  obtain rfl : @Fν = @Gν := by
    funext T U W s i j h
    exact eq_of_heq (ν s h)
  obtain rfl : @Fo = @Go := by
    funext S hS i j h
    exact eq_of_heq (one hS h)
  rfl

/-- Icons between equal morphisms with equal components are equal. -/
theorem Icon.heq_of_app {M M' : LevelData k m P} (hL : L = M) (hL' : L' = M')
    {F₁ G₁ : LevelHom L L'} {F₂ G₂ : LevelHom M M'} (hF : HEq F₁ F₂) (hG : HEq G₁ G₂)
    {η₁ : F₁ ⟶ G₁} {η₂ : F₂ ⟶ G₂}
    (hη : ∀ S, HEq (η₁.app S) (η₂.app S)) : HEq η₁ η₂ := by
  subst hL hL'
  cases eq_of_heq hF
  cases eq_of_heq hG
  exact heq_of_eq (hom_ext fun S ↦ eq_of_heq (hη S))

/-- Isomorphisms between equal morphisms with equal components are equal. -/
theorem iso_heq_of_app {M M' : LevelData k m P} (hL : L = M) (hL' : L' = M')
    {F₁ G₁ : LevelHom L L'} {F₂ G₂ : LevelHom M M'} (hF : HEq F₁ F₂) (hG : HEq G₁ G₂)
    {τ₁ : F₁ ≅ G₁} {τ₂ : F₂ ≅ G₂} (hτ : ∀ S, HEq (τ₁.hom.app S) (τ₂.hom.app S)) : HEq τ₁ τ₂ := by
  subst hL hL'
  cases eq_of_heq hF
  cases eq_of_heq hG
  exact heq_of_eq (Iso.ext (hom_ext fun S ↦ eq_of_heq (hτ S)))

end LevelHom

end BraidedDualizability.TensModel

end
