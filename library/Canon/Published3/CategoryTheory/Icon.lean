/-
Icons between lax functors of bicategories.
-/
import Mathlib.CategoryTheory.Bicategory.EqToHom
import Mathlib.CategoryTheory.Bicategory.Functor.Lax

/-!
# Icons

Two lax functors `F` and `G` between bicategories that agree on objects can be compared without
1-morphisms: an icon from `F` to `G` consists of a 2-morphism `F f ⟶ G f` for every 1-morphism `f`.
The name stands for an oplax natural transformation whose components are identities.

## Main definitions

* `Published3.Icon F G`: icons from `F` to `G`.
* `Published3.Icon.refl`, `Published3.Icon.trans`, `Published3.Icon.hcomp`: the identity icon, the
  vertical and the horizontal composition of icons.
-/

namespace Published3

open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]

/-- The identification of two categories of 1-morphisms whose source and target are equal. -/
def homCast {x x' y y' : C} (hx : x = x') (hy : y = y') : (x' ⟶ y') ⥤ (x ⟶ y) :=
  match hx, hy with
  | rfl, rfl => 𝟭 _

theorem homCast_id {x x' : C} (hx : x = x') : 𝟙 x = (homCast hx hx).obj (𝟙 x') := by
  subst hx
  rfl

theorem homCast_comp {x x' y y' z z' : C} (hx : x = x') (hy : y = y') (hz : z = z') (f : x' ⟶ y')
    (g : y' ⟶ z') :
    (homCast hx hy).obj f ≫ (homCast hy hz).obj g = (homCast hx hz).obj (f ≫ g) := by
  subst hx hy hz
  rfl

/-- An **icon** between lax functors `F` and `G` that agree on objects: a 2-morphism `F f ⟶ G f` for
every 1-morphism `f`, natural in `f` and compatible with the structure morphisms of `F` and `G` for
units and compositions.  It is the same as an oplax natural transformation from `F` to `G` whose
components are identities.

See more: standard notion (S. Lack, Icons, Applied Categorical Structures 18 (2010))
See more: schommer-pries-thesis-2d-extended-tqft p.193 -/
@[ext]
structure Icon (F G : B ⥤ᴸ C) where
  /-- The functors agree on objects. -/
  obj_eq (a : B) : F.obj a = G.obj a
  /-- The 2-morphism from `F f` to `G f`. -/
  app {a b : B} (f : a ⟶ b) : F.map f ⟶ (homCast (obj_eq a) (obj_eq b)).obj (G.map f)
  /-- It is natural. -/
  naturality {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ≫ app g = app f ≫ (homCast (obj_eq a) (obj_eq b)).map (G.map₂ η)
  /-- It is compatible with the units. -/
  mapId_app (a : B) : F.mapId a ≫ app (𝟙 a) =
    eqToHom (homCast_id (obj_eq a)) ≫ (homCast (obj_eq a) (obj_eq a)).map (G.mapId a)
  /-- It is compatible with compositions. -/
  mapComp_app {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : F.mapComp f g ≫ app (f ≫ g) =
    (app f ▷ F.map g ≫ _ ◁ app g) ≫ eqToHom (homCast_comp (obj_eq a) (obj_eq b) (obj_eq c) _ _) ≫
      (homCast (obj_eq a) (obj_eq c)).map (G.mapComp f g)

namespace Icon

theorem refl_mapComp_app {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (η : f ≫ g ⟶ h) :
    η ≫ 𝟙 h = (𝟙 f ▷ g ≫ f ◁ 𝟙 g) ≫ 𝟙 (f ≫ g) ≫ η := by
  simp

/-- The **identity icon** of a lax functor. -/
def refl (F : B ⥤ᴸ C) : Icon F F where
  obj_eq _ := rfl
  app f := 𝟙 (F.map f)
  naturality _ := (Category.comp_id _).trans (Category.id_comp _).symm
  mapId_app _ := (Category.comp_id _).trans (Category.id_comp _).symm
  mapComp_app f g := refl_mapComp_app (F.mapComp f g)

section Trans

variable {x x' x'' y y' y'' z z' z'' : C} {hx : x = x'} {hx' : x' = x''} {hy : y = y'}
  {hy' : y' = y''} {hz : z = z'} {hz' : z' = z''}

theorem homCast_trans (f : x'' ⟶ y'') : (homCast hx hy).obj ((homCast hx' hy').obj f) =
    (homCast (hx.trans hx') (hy.trans hy')).obj f := by
  subst hx hx' hy hy'
  rfl

theorem trans_naturality {f f₁ : x ⟶ y} {g g₁ : x' ⟶ y'} {h h₁ : x'' ⟶ y''} {η : f ⟶ f₁}
    {θ : g ⟶ g₁} {κ : h ⟶ h₁} {a : f ⟶ (homCast hx hy).obj g} {a₁ : f₁ ⟶ (homCast hx hy).obj g₁}
    {b : g ⟶ (homCast hx' hy').obj h} {b₁ : g₁ ⟶ (homCast hx' hy').obj h₁}
    (ha : η ≫ a₁ = a ≫ (homCast hx hy).map θ) (hb : θ ≫ b₁ = b ≫ (homCast hx' hy').map κ) :
    η ≫ a₁ ≫ (homCast hx hy).map b₁ ≫ eqToHom (homCast_trans _) =
      (a ≫ (homCast hx hy).map b ≫ eqToHom (homCast_trans _)) ≫
        (homCast (hx.trans hx') (hy.trans hy')).map κ := by
  subst hx hx' hy hy'
  change f ⟶ g at a
  change f₁ ⟶ g₁ at a₁
  change g ⟶ h at b
  change g₁ ⟶ h₁ at b₁
  change η ≫ a₁ = a ≫ θ at ha
  change θ ≫ b₁ = b ≫ κ at hb
  change η ≫ a₁ ≫ b₁ ≫ 𝟙 _ = (a ≫ b ≫ 𝟙 _) ≫ κ
  simp only [Category.comp_id, Category.assoc]
  rw [reassoc_of% ha, hb]

theorem trans_mapId_app {f : x ⟶ x} {g : x' ⟶ x'} {h : x'' ⟶ x''} {η : 𝟙 x ⟶ f} {θ : 𝟙 x' ⟶ g}
    {κ : 𝟙 x'' ⟶ h} {a : f ⟶ (homCast hx hx).obj g} {b : g ⟶ (homCast hx' hx').obj h}
    (ha : η ≫ a = eqToHom (homCast_id hx) ≫ (homCast hx hx).map θ)
    (hb : θ ≫ b = eqToHom (homCast_id hx') ≫ (homCast hx' hx').map κ) :
    η ≫ a ≫ (homCast hx hx).map b ≫ eqToHom (homCast_trans _) =
      eqToHom (homCast_id (hx.trans hx')) ≫
        (homCast (hx.trans hx') (hx.trans hx')).map κ := by
  subst hx hx'
  change f ⟶ g at a
  change g ⟶ h at b
  change η ≫ a = 𝟙 _ ≫ θ at ha
  change θ ≫ b = 𝟙 _ ≫ κ at hb
  change η ≫ a ≫ b ≫ 𝟙 _ = 𝟙 _ ≫ κ
  rw [reassoc_of% ha, Category.id_comp, reassoc_of% hb, Category.comp_id]

theorem trans_mapComp_app {f₁ : x ⟶ y} {f₂ : y ⟶ z} {f : x ⟶ z} {g₁ : x' ⟶ y'} {g₂ : y' ⟶ z'}
    {g : x' ⟶ z'} {h₁ : x'' ⟶ y''} {h₂ : y'' ⟶ z''} {h : x'' ⟶ z''} {η : f₁ ≫ f₂ ⟶ f}
    {θ : g₁ ≫ g₂ ⟶ g} {κ : h₁ ≫ h₂ ⟶ h} {a₁ : f₁ ⟶ (homCast hx hy).obj g₁}
    {a₂ : f₂ ⟶ (homCast hy hz).obj g₂} {a : f ⟶ (homCast hx hz).obj g}
    {b₁ : g₁ ⟶ (homCast hx' hy').obj h₁} {b₂ : g₂ ⟶ (homCast hy' hz').obj h₂}
    {b : g ⟶ (homCast hx' hz').obj h}
    (ha : η ≫ a = (a₁ ▷ f₂ ≫ _ ◁ a₂) ≫ eqToHom (homCast_comp hx hy hz _ _) ≫
      (homCast hx hz).map θ)
    (hb : θ ≫ b = (b₁ ▷ g₂ ≫ _ ◁ b₂) ≫ eqToHom (homCast_comp hx' hy' hz' _ _) ≫
      (homCast hx' hz').map κ) :
    η ≫ a ≫ (homCast hx hz).map b ≫ eqToHom (homCast_trans _) =
      ((a₁ ≫ (homCast hx hy).map b₁ ≫ eqToHom (homCast_trans _)) ▷ f₂ ≫
          _ ◁ (a₂ ≫ (homCast hy hz).map b₂ ≫ eqToHom (homCast_trans _))) ≫
        eqToHom (homCast_comp (hx.trans hx') (hy.trans hy') (hz.trans hz') _ _) ≫
          (homCast (hx.trans hx') (hz.trans hz')).map κ := by
  subst hx hx' hy hy' hz hz'
  change f ⟶ g at a
  change g ⟶ h at b
  change f₁ ⟶ g₁ at a₁
  change g₁ ⟶ h₁ at b₁
  change f₂ ⟶ g₂ at a₂
  change g₂ ⟶ h₂ at b₂
  change η ≫ a = (a₁ ▷ f₂ ≫ g₁ ◁ a₂) ≫ 𝟙 _ ≫ θ at ha
  change θ ≫ b = (b₁ ▷ g₂ ≫ h₁ ◁ b₂) ≫ 𝟙 _ ≫ κ at hb
  change η ≫ a ≫ b ≫ 𝟙 _ = ((a₁ ≫ b₁ ≫ 𝟙 _) ▷ f₂ ≫ h₁ ◁ (a₂ ≫ b₂ ≫ 𝟙 _)) ≫ 𝟙 _ ≫ κ
  simp only [Category.comp_id, Category.id_comp, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp] at *
  rw [reassoc_of% ha, hb, whisker_exchange_assoc]

end Trans

/-- The **vertical composition** of icons. -/
def trans {F G H : B ⥤ᴸ C} (α : Icon F G) (β : Icon G H) : Icon F H where
  obj_eq a := (α.obj_eq a).trans (β.obj_eq a)
  app f := α.app f ≫ (homCast _ _).map (β.app f) ≫ eqToHom (homCast_trans _)
  naturality η := trans_naturality (α.naturality η) (β.naturality η)
  mapId_app a := trans_mapId_app (α.mapId_app a) (β.mapId_app a)
  mapComp_app f g := trans_mapComp_app (α.mapComp_app f g) (β.mapComp_app f g)

section WhiskerRight

variable (G : C ⥤ᴸ D) {x x' y y' z z' : C} {hx : x = x'} {hy : y = y'} {hz : z = z'}

theorem map_homCast (f : x' ⟶ y') : G.map ((homCast hx hy).obj f) =
    (homCast (congrArg G.obj hx) (congrArg G.obj hy)).obj (G.map f) := by
  subst hx hy
  rfl

theorem whiskerRight_naturality {f f₁ : x ⟶ y} {g g₁ : x' ⟶ y'} {η : f ⟶ f₁} {θ : g ⟶ g₁}
    {a : f ⟶ (homCast hx hy).obj g} {a₁ : f₁ ⟶ (homCast hx hy).obj g₁}
    (ha : η ≫ a₁ = a ≫ (homCast hx hy).map θ) :
    G.map₂ η ≫ G.map₂ a₁ ≫ eqToHom (map_homCast G _) =
      (G.map₂ a ≫ eqToHom (map_homCast G _)) ≫
        (homCast (congrArg G.obj hx) (congrArg G.obj hy)).map (G.map₂ θ) := by
  subst hx hy
  change f ⟶ g at a
  change f₁ ⟶ g₁ at a₁
  change η ≫ a₁ = a ≫ θ at ha
  change G.map₂ η ≫ G.map₂ a₁ ≫ 𝟙 _ = (G.map₂ a ≫ 𝟙 _) ≫ G.map₂ θ
  simp only [Category.comp_id, ← G.map₂_comp, ha]

theorem whiskerRight_mapId_app {f : x ⟶ x} {g : x' ⟶ x'} {η : 𝟙 x ⟶ f} {θ : 𝟙 x' ⟶ g}
    {a : f ⟶ (homCast hx hx).obj g}
    (ha : η ≫ a = eqToHom (homCast_id hx) ≫ (homCast hx hx).map θ) :
    (G.mapId x ≫ G.map₂ η) ≫ G.map₂ a ≫ eqToHom (map_homCast G _) =
      eqToHom (homCast_id (congrArg G.obj hx)) ≫
        (homCast (congrArg G.obj hx) (congrArg G.obj hx)).map (G.mapId x' ≫ G.map₂ θ) := by
  subst hx
  change f ⟶ g at a
  change η ≫ a = 𝟙 _ ≫ θ at ha
  change (G.mapId x ≫ G.map₂ η) ≫ G.map₂ a ≫ 𝟙 _ = 𝟙 _ ≫ G.mapId x ≫ G.map₂ θ
  rw [Category.id_comp] at ha
  simp only [Category.comp_id, Category.id_comp, Category.assoc, ← G.map₂_comp, ha]

theorem whiskerRight_mapComp_app {f₁ : x ⟶ y} {f₂ : y ⟶ z} {f : x ⟶ z} {g₁ : x' ⟶ y'}
    {g₂ : y' ⟶ z'} {g : x' ⟶ z'} {η : f₁ ≫ f₂ ⟶ f} {θ : g₁ ≫ g₂ ⟶ g}
    {a₁ : f₁ ⟶ (homCast hx hy).obj g₁} {a₂ : f₂ ⟶ (homCast hy hz).obj g₂}
    {a : f ⟶ (homCast hx hz).obj g}
    (ha : η ≫ a = (a₁ ▷ f₂ ≫ _ ◁ a₂) ≫ eqToHom (homCast_comp hx hy hz _ _) ≫
      (homCast hx hz).map θ) :
    (G.mapComp f₁ f₂ ≫ G.map₂ η) ≫ G.map₂ a ≫ eqToHom (map_homCast G _) =
      ((G.map₂ a₁ ≫ eqToHom (map_homCast G _)) ▷ G.map f₂ ≫
          _ ◁ (G.map₂ a₂ ≫ eqToHom (map_homCast G _))) ≫
        eqToHom (homCast_comp (congrArg G.obj hx) (congrArg G.obj hy) (congrArg G.obj hz) _ _) ≫
          (homCast (congrArg G.obj hx) (congrArg G.obj hz)).map
            (G.mapComp g₁ g₂ ≫ G.map₂ θ) := by
  subst hx hy hz
  change f ⟶ g at a
  change f₁ ⟶ g₁ at a₁
  change f₂ ⟶ g₂ at a₂
  change η ≫ a = (a₁ ▷ f₂ ≫ g₁ ◁ a₂) ≫ 𝟙 _ ≫ θ at ha
  change (G.mapComp f₁ f₂ ≫ G.map₂ η) ≫ G.map₂ a ≫ 𝟙 _ =
    ((G.map₂ a₁ ≫ 𝟙 _) ▷ G.map f₂ ≫ G.map g₁ ◁ (G.map₂ a₂ ≫ 𝟙 _)) ≫
      𝟙 _ ≫ G.mapComp g₁ g₂ ≫ G.map₂ θ
  simp only [Category.comp_id, Category.id_comp, Category.assoc] at *
  rw [← G.map₂_comp, ha]
  simp

end WhiskerRight

/-- An icon between functors to `C` is carried by a lax functor from `C`. -/
def whiskerRight {F F' : B ⥤ᴸ C} (α : Icon F F') (G : C ⥤ᴸ D) : Icon (F.comp G) (F'.comp G) where
  obj_eq a := congrArg G.obj (α.obj_eq a)
  app f := G.map₂ (α.app f) ≫ eqToHom (map_homCast G _)
  naturality η := whiskerRight_naturality G (α.naturality η)
  mapId_app a := whiskerRight_mapId_app G (α.mapId_app a)
  mapComp_app f g := whiskerRight_mapComp_app G (α.mapComp_app f g)

section WhiskerLeft

variable {G G' : C ⥤ᴸ D} (β : Icon G G') {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}

theorem mapId_map₂_app {f : x ⟶ x} (η : 𝟙 x ⟶ f) : (G.mapId x ≫ G.map₂ η) ≫ β.app f =
    eqToHom (homCast_id (β.obj_eq x)) ≫
      (homCast (β.obj_eq x) (β.obj_eq x)).map (G'.mapId x ≫ G'.map₂ η) := by
  rw [Functor.map_comp, Category.assoc, β.naturality, reassoc_of% (β.mapId_app x)]

theorem mapComp_map₂_app (η : f ≫ g ⟶ h) : (G.mapComp f g ≫ G.map₂ η) ≫ β.app h =
    (β.app f ▷ G.map g ≫ _ ◁ β.app g) ≫
      eqToHom (homCast_comp (β.obj_eq x) (β.obj_eq y) (β.obj_eq z) _ _) ≫
        (homCast (β.obj_eq x) (β.obj_eq z)).map (G'.mapComp f g ≫ G'.map₂ η) := by
  rw [Functor.map_comp, Category.assoc, β.naturality, reassoc_of% (β.mapComp_app f g)]
  exact (Category.assoc (β.app f ▷ G.map g) _ _).symm

end WhiskerLeft

/-- An icon between functors from `C` is restricted along a lax functor to `C`. -/
def whiskerLeft (F : B ⥤ᴸ C) {G G' : C ⥤ᴸ D} (β : Icon G G') : Icon (F.comp G) (F.comp G') where
  obj_eq a := β.obj_eq (F.obj a)
  app f := β.app (F.map f)
  naturality η := β.naturality (F.map₂ η)
  mapId_app a := mapId_map₂_app β (F.mapId a)
  mapComp_app f g := mapComp_map₂_app β (F.mapComp f g)

/-- The **horizontal composition** of icons from `F` to `F'` and from `G` to `G'` is an icon between
the composites of the functors: `G F f ⟶ G F' f ⟶ G' F' f` for every 1-morphism `f`.

See more: standard notion (S. Lack, Icons, Applied Categorical Structures 18 (2010)) -/
def hcomp {F F' : B ⥤ᴸ C} {G G' : C ⥤ᴸ D} (α : Icon F F') (β : Icon G G') :
    Icon (F.comp G) (F'.comp G') :=
  (whiskerRight α G).trans (whiskerLeft F' β)

end Icon

end Published3
