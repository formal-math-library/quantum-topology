import Canon.PrTensor.Presentation.Proofs.Model.CollageInverse
import Canon.PrTensor.Presentation.Proofs.Model.CollagePoint
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Collages induced along equivalences

Categories of cells with equivalences to those of a collage, compositions and units, and
isomorphisms comparing the latter with those of the collage, are a collage in exactly one way for
which the equivalences are a morphism of collages. A collage mapping by equivalences to another
one is the induced one, so that prescribed parts stay strictly equal.

## Main definitions

* `BraidedDualizability.BrTensModel.CollageSource`: the data.
* `BraidedDualizability.BrTensModel.CollageSource.collage`: the induced collage.
* `BraidedDualizability.BrTensModel.CollageSource.toHom`: the morphism out of it.
* `BraidedDualizability.BrTensModel.CollageSource.ofHom`: the data of a morphism of collages.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel

open Canon BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k]

/-- A functor is cocontinuous linear if its composite with a fully faithful cocontinuous linear
functor is. -/
theorem isCocontinuousLinear_of_comp {X Y Z : Type (u + 1)} [Category.{u} X] [Preadditive X]
    [Linear k X] [Category.{u} Y] [Preadditive Y] [Linear k Y] [Category.{u} Z] [Preadditive Z]
    [Linear k Z] (F : X ⥤ Y) (G : Y ⥤ Z) [G.Full] [G.Faithful] (hG : IsCocontinuousLinear k G)
    (h : IsCocontinuousLinear k (F ⋙ G)) : IsCocontinuousLinear k F := by
  obtain ⟨_, _, _⟩ := h
  obtain ⟨_, _, _⟩ := hG
  refine ⟨⟨fun {a b f g} ↦ G.map_injective ?_⟩, ⟨fun {a b} f r ↦ G.map_injective ?_⟩,
    preservesColimits_of_reflects_of_preserves F G⟩
  · rw [G.map_add]
    exact (F ⋙ G).map_add
  · rw [G.map_smul]
    exact (F ⋙ G).map_smul r f

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- Data inducing a collage along equivalences to the cells of a given one. -/
structure CollageSource (B : Collage k P) where
  /-- The categories of cells. -/
  hom : ∀ i j : P, i ≤ j → PrCode k
  /-- The equivalences. -/
  app : ∀ (i j : P) (h : i ≤ j), (hom i j h).Obj ⥤ B.Cell i j h
  /-- They are cocontinuous linear. -/
  cocontinuous : ∀ i j h, IsCocontinuousLinear k (app i j h)
  /-- They are equivalences. -/
  isEquivalence : ∀ i j h, (app i j h).IsEquivalence
  /-- The compositions. -/
  comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    (hom i j h).Obj ⥤ (hom j l h').Obj ⥤ (hom i l (h.trans h')).Obj
  /-- The units. -/
  unit : ∀ i : P, (hom i i le_rfl).Obj
  /-- The comparison for composition. -/
  μ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (hom i j h).Obj) (Y : (hom j l h').Obj),
    B.mul h h' ((app i j h).obj X) ((app j l h').obj Y) ≅
      (app i l (h.trans h')).obj (((comp h h').obj X).obj Y)
  /-- The comparison for units. -/
  ε : ∀ i, B.unit i ≅ (app i i le_rfl).obj (unit i)
  /-- The comparison is natural in the first variable. -/
  μ_naturality_left : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : (hom i j h).Obj} (f : X ⟶ X')
    (Y : (hom j l h').Obj),
    B.mulRight h h' ((app i j h).map f) ((app j l h').obj Y) ≫ (μ h h' X' Y).hom =
      (μ h h' X Y).hom ≫ (app i l (h.trans h')).map (((comp h h').map f).app Y)
  /-- The comparison is natural in the second variable. -/
  μ_naturality_right : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (hom i j h).Obj)
    {Y Y' : (hom j l h').Obj} (g : Y ⟶ Y'),
    B.mulLeft h h' ((app i j h).obj X) ((app j l h').map g) ≫ (μ h h' X Y').hom =
      (μ h h' X Y).hom ≫ (app i l (h.trans h')).map (((comp h h').obj X).map g)

namespace CollageSource

variable {B : Collage k P} (T : CollageSource B)

/-- The functors of the data are equivalences. -/
instance isEquivalence_app (i j : P) (h : i ≤ j) : (T.app i j h).IsEquivalence :=
  T.isEquivalence i j h

/-- The image of a composite with a fixed second factor. -/
theorem map_comp_left {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : (T.hom i j h).Obj}
    (f : X ⟶ X') (Y : (T.hom j l h').Obj) :
    (T.app i l (h.trans h')).map (((T.comp h h').map f).app Y) =
      (T.μ h h' X Y).inv ≫ B.mulRight h h' ((T.app i j h).map f) ((T.app j l h').obj Y) ≫
        (T.μ h h' X' Y).hom := by
  rw [T.μ_naturality_left, Iso.inv_hom_id_assoc]

/-- The image of a composite with a fixed first factor. -/
theorem map_comp_right {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (T.hom i j h).Obj)
    {Y Y' : (T.hom j l h').Obj} (g : Y ⟶ Y') :
    (T.app i l (h.trans h')).map (((T.comp h h').obj X).map g) =
      (T.μ h h' X Y).inv ≫ B.mulLeft h h' ((T.app i j h).obj X) ((T.app j l h').map g) ≫
        (T.μ h h' X Y').hom := by
  rw [T.μ_naturality_right, Iso.inv_hom_id_assoc]

/-- The induced associator. -/
def assoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (X : (T.hom i j h).Obj)
    (Y : (T.hom j l h').Obj) (Z : (T.hom l p h'').Obj) :
    ((T.comp (h.trans h') h'').obj (((T.comp h h').obj X).obj Y)).obj Z ≅
      ((T.comp h (h'.trans h'')).obj X).obj (((T.comp h' h'').obj Y).obj Z) :=
  (T.app i p ((h.trans h').trans h'')).preimageIso
    ((T.μ (h.trans h') h'' _ Z).symm ≪≫ B.mulIso _ h'' (T.μ h h' X Y).symm (Iso.refl _) ≪≫
      B.assoc h h' h'' _ _ _ ≪≫ B.mulIso h _ (Iso.refl _) (T.μ h' h'' Y Z) ≪≫
        T.μ h (h'.trans h'') X _)

/-- The image of the induced associator. -/
theorem map_assoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (X : (T.hom i j h).Obj)
    (Y : (T.hom j l h').Obj) (Z : (T.hom l p h'').Obj) :
    (T.app i p ((h.trans h').trans h'')).map (T.assoc h h' h'' X Y Z).hom =
      (T.μ (h.trans h') h'' _ Z).inv ≫ B.mulRight _ h'' (T.μ h h' X Y).inv _ ≫
        (B.assoc h h' h'' _ _ _).hom ≫ B.mulLeft h _ _ (T.μ h' h'' Y Z).hom ≫
          (T.μ h (h'.trans h'') X _).hom := by
  simp [assoc, Collage.mulIso_hom, Collage.mulHom_id_right, Collage.mulHom_id_left]

/-- The induced left unitor at an object. -/
def luApp {i j : P} (h : i ≤ j) (X : (T.hom i j h).Obj) :
    ((T.comp le_rfl h).obj (T.unit i)).obj X ≅ X :=
  (T.app i j h).preimageIso
    ((T.μ le_rfl h (T.unit i) X).symm ≪≫ B.mulIso le_rfl h (T.ε i).symm (Iso.refl _) ≪≫
      B.lu h _)

/-- The image of the induced left unitor. -/
theorem map_luApp {i j : P} (h : i ≤ j) (X : (T.hom i j h).Obj) :
    (T.app i j h).map (T.luApp h X).hom =
      (T.μ le_rfl h (T.unit i) X).inv ≫ B.mulRight le_rfl h (T.ε i).inv _ ≫
        (B.lu h ((T.app i j h).obj X)).hom := by
  simp [luApp, Collage.mulIso_hom, Collage.mulHom_id_right]

/-- The induced right unitor at an object. -/
def ruApp {i j : P} (h : i ≤ j) (X : (T.hom i j h).Obj) :
    ((T.comp h le_rfl).obj X).obj (T.unit j) ≅ X :=
  (T.app i j h).preimageIso
    ((T.μ h le_rfl X (T.unit j)).symm ≪≫ B.mulIso h le_rfl (Iso.refl _) (T.ε j).symm ≪≫
      B.ru h _)

/-- The image of the induced right unitor. -/
theorem map_ruApp {i j : P} (h : i ≤ j) (X : (T.hom i j h).Obj) :
    (T.app i j h).map (T.ruApp h X).hom =
      (T.μ h le_rfl X (T.unit j)).inv ≫ B.mulLeft h le_rfl _ (T.ε j).inv ≫
        (B.ru h ((T.app i j h).obj X)).hom := by
  simp [ruApp, Collage.mulIso_hom, Collage.mulHom_id_left]

/-- Composition with a fixed second factor on an isomorphism and its inverse. -/
theorem mulRight_hom_inv {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : B.Cell i j h}
    (f : X ≅ X') (Y : B.Cell j l h') {Z : B.Cell i l (h.trans h')}
    (g : B.mul h h' X Y ⟶ Z) :
    B.mulRight h h' f.hom Y ≫ B.mulRight h h' f.inv Y ≫ g = g := by
  rw [← B.mulRight_comp_assoc, f.hom_inv_id]
  simp [Collage.mulRight]

/-- Composition with a fixed first factor on an isomorphism and its inverse. -/
theorem mulLeft_hom_inv {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    {Y Y' : B.Cell j l h'} (f : Y ≅ Y') {Z : B.Cell i l (h.trans h')}
    (g : B.mul h h' X Y ⟶ Z) :
    B.mulLeft h h' X f.hom ≫ B.mulLeft h h' X f.inv ≫ g = g := by
  rw [← B.mulLeft_comp_assoc, f.hom_inv_id]
  simp [Collage.mulLeft]

/-- An isomorphism and its inverse cancel in the middle of three composed cells. -/
theorem mulLeft_mulRight_hom_inv {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : B.Cell i j h) {Y Y' : B.Cell j l h'} (f : Y ≅ Y') (Z : B.Cell l p h'')
    {W : B.Cell i p (h.trans (h'.trans h''))}
    (g : B.mul h (h'.trans h'') X (B.mul h' h'' Y Z) ⟶ W) :
    B.mulLeft h _ X (B.mulRight h' h'' f.hom Z) ≫ B.mulLeft h _ X (B.mulRight h' h'' f.inv Z) ≫
      g = g := by
  rw [← B.mulLeft_comp_assoc, ← B.mulRight_comp, f.hom_inv_id]
  simp [Collage.mulLeft, Collage.mulRight]

theorem cocontinuous_comp_left {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (T.hom i j h).Obj) :
    IsCocontinuousLinear k ((T.comp h h').obj X) :=
  isCocontinuousLinear_of_comp _ (T.app i l (h.trans h')) (T.cocontinuous _ _ _)
    (((T.cocontinuous j l h').comp (B.cocontinuous_left h h' ((T.app i j h).obj X))).of_iso
      (NatIso.ofComponents (fun Y ↦ T.μ h h' X Y) fun g ↦ T.μ_naturality_right h h' X g))

theorem cocontinuous_comp_right {i j l : P} (h : i ≤ j) (h' : j ≤ l) (Y : (T.hom j l h').Obj) :
    IsCocontinuousLinear k ((T.comp h h').flip.obj Y) :=
  isCocontinuousLinear_of_comp _ (T.app i l (h.trans h')) (T.cocontinuous _ _ _)
    (((T.cocontinuous i j h).comp (B.cocontinuous_right h h' ((T.app j l h').obj Y))).of_iso
      (NatIso.ofComponents (fun X ↦ T.μ h h' X Y) fun f ↦ T.μ_naturality_left h h' f Y))

/-- The induced left unitor. -/
def leftUnitor {i j : P} (h : i ≤ j) : (T.comp le_rfl h).obj (T.unit i) ≅ 𝟭 _ :=
  NatIso.ofComponents (T.luApp h) fun {X Y} f ↦ (T.app i j h).map_injective (by
    simp only [Functor.map_comp, map_comp_right, Category.assoc, Functor.id_map]
    erw [T.map_luApp h Y, T.map_luApp h X, Iso.hom_inv_id_assoc, Category.assoc, Category.assoc]
    rw [reassoc_of% (B.exchange le_rfl h (T.ε i).inv ((T.app i j h).map f))]
    erw [B.lu_naturality])

/-- The induced right unitor. -/
def rightUnitor {i j : P} (h : i ≤ j) : (T.comp h le_rfl).flip.obj (T.unit j) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ T.ruApp h X) fun {X Y} f ↦ (T.app i j h).map_injective (by
    simp only [Functor.flip_obj_map, Functor.map_comp, map_comp_left, Category.assoc,
      Functor.id_map]
    erw [T.map_ruApp h Y, T.map_ruApp h X, Iso.hom_inv_id_assoc, Category.assoc, Category.assoc]
    rw [← reassoc_of% (B.exchange h le_rfl ((T.app i j h).map f) (T.ε j).inv)]
    erw [B.ru_naturality])

/-- The induced collage. -/
def collage : Collage k P where
  hom := T.hom
  comp := T.comp
  cocontinuous_left := T.cocontinuous_comp_left
  cocontinuous_right := T.cocontinuous_comp_right
  unit := T.unit
  assoc := T.assoc
  assoc_naturality_left {i j l p} h h' h'' {X X'} f Y Z :=
    (T.app i p ((h.trans h').trans h'')).map_injective (by
      simp only [Functor.map_comp, map_assoc, map_comp_left, Category.assoc, Iso.hom_inv_id_assoc,
        Collage.mulRight_comp]
      rw [mulRight_hom_inv, reassoc_of% (B.assoc_naturality_left h h' h''),
        ← reassoc_of% (B.exchange h (h'.trans h'') ((T.app i j h).map f) (T.μ h' h'' Y Z).hom)])
  assoc_naturality_middle {i j l p} h h' h'' X {Y Y'} g Z :=
    (T.app i p ((h.trans h').trans h'')).map_injective (by
      simp only [Functor.map_comp, map_assoc, map_comp_left, map_comp_right, Category.assoc,
        Iso.hom_inv_id_assoc, Collage.mulRight_comp]
      rw [mulRight_hom_inv, reassoc_of% (B.assoc_naturality_middle h h' h''),
        mulLeft_hom_inv])
  assoc_naturality_right {i j l p} h h' h'' X Y {Z Z'} e :=
    (T.app i p ((h.trans h').trans h'')).map_injective (by
      simp only [Functor.map_comp, map_assoc, map_comp_right, Category.assoc,
        Iso.hom_inv_id_assoc]
      rw [mulLeft_hom_inv, reassoc_of% (B.exchange (h.trans h') h'' (T.μ h h' X Y).inv
          ((T.app l p h'').map e)),
        reassoc_of% (B.assoc_naturality_right h h' h'')])
  leftUnitor := T.leftUnitor
  rightUnitor := T.rightUnitor
  pentagon {i j l p q} h h' h'' e X Y Z W :=
    (T.app i q (((h.trans h').trans h'').trans e)).map_injective (by
      simp only [Functor.map_comp, map_assoc, map_comp_left, map_comp_right, Category.assoc,
        Iso.hom_inv_id_assoc, Collage.mulRight_comp]
      rw [mulRight_hom_inv, reassoc_of% (B.assoc_naturality_middle h (h'.trans h'') e),
        mulLeft_hom_inv]
      erw [mulLeft_mulRight_hom_inv, reassoc_of% (B.pentagon h h' h'' e),
        reassoc_of% (B.exchange (h.trans h') (h''.trans e) (T.μ h h' X Y).inv
          (T.μ h'' e Z W).hom),
        reassoc_of% (B.assoc_naturality_right h h' (h''.trans e)),
        ← reassoc_of% (B.assoc_naturality_left (h.trans h') h'' e)])
  triangle {i j l} h h' X Y :=
    (T.app i l (h.trans h')).map_injective (by
      change (T.app i l (h.trans h')).map ((T.assoc h le_rfl h' X (T.unit j) Y).hom ≫
        ((T.comp h h').obj X).map (T.luApp h' Y).hom) =
          (T.app i l (h.trans h')).map (((T.comp h h').map (T.ruApp h X).hom).app Y)
      simp only [Functor.map_comp, map_assoc, map_comp_left, map_comp_right, map_luApp, map_ruApp,
        Category.assoc, Iso.hom_inv_id_assoc, Collage.mulRight_comp]
      rw [mulLeft_hom_inv, ← reassoc_of% (B.assoc_naturality_middle h le_rfl h'),
        ]
      erw [reassoc_of% (B.triangle h h')]
      rfl)

/-- The morphism of collages out of the induced collage. -/
def toHom : CollageHom T.collage B where
  app := T.app
  cocontinuous := T.cocontinuous
  isEquivalence i := T.isEquivalence i i le_rfl
  μ := T.μ
  ε := T.ε
  μ_naturality_left := T.μ_naturality_left
  μ_naturality_right := T.μ_naturality_right
  μ_assoc h h' h'' X Y Z := by
    change _ ≫ (T.μ (h.trans h') h'' _ Z).hom ≫ _ = _
    erw [T.map_assoc, Iso.hom_inv_id_assoc, mulRight_hom_inv]
    rfl
  μ_lu {i j} h X := by
    change _ ≫ _ ≫ (T.app i j h).map (T.luApp h X).hom = _
    erw [T.map_luApp, Iso.hom_inv_id_assoc, mulRight_hom_inv]
  μ_ru {i j} h X := by
    change _ ≫ _ ≫ (T.app i j h).map (T.ruApp h X).hom = _
    erw [T.map_ruApp, Iso.hom_inv_id_assoc, mulLeft_hom_inv]

instance isEquivalence_toHom (i j : P) (h : i ≤ j) : (T.toHom.app i j h).IsEquivalence :=
  T.isEquivalence i j h

/-- The data of a morphism of collages whose functors are equivalences. -/
abbrev ofHom {A : Collage k P} (F : CollageHom A B) [∀ i j h, (F.app i j h).IsEquivalence] :
    CollageSource B where
  hom := A.hom
  app := F.app
  cocontinuous := F.cocontinuous
  isEquivalence _ _ _ := inferInstance
  comp := A.comp
  unit := A.unit
  μ := F.μ
  ε := F.ε
  μ_naturality_left := F.μ_naturality_left
  μ_naturality_right := F.μ_naturality_right

/-- A collage mapping by equivalences is the induced one. -/
theorem collage_ofHom {A : Collage k P} (F : CollageHom A B)
    [∀ i j h, (F.app i j h).IsEquivalence] : (ofHom F).collage = A := by
  refine Collage.ext_of_heq (fun _ _ _ ↦ rfl) (fun _ _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun {i j l p} h h' h'' ↦ heq_of_eq ?_) (fun {i j} h ↦ heq_of_eq ?_)
    fun {i j} h ↦ heq_of_eq ?_
  · funext X Y Z
    refine Iso.ext ((F.app i p ((h.trans h').trans h'')).map_injective ?_)
    erw [(ofHom F).map_assoc h h' h'' X Y Z]
    dsimp only [ofHom]
    erw [Iso.inv_comp_eq, ← F.μ_assoc h h' h'' X Y Z]
    rw [← B.mulRight_comp_assoc, Iso.inv_hom_id]
    simp [Collage.mulRight]
    rfl
  · refine Iso.ext (NatTrans.ext (funext fun X ↦ (F.app i j h).map_injective ?_))
    erw [(ofHom F).map_luApp h X, Iso.inv_comp_eq]
    dsimp only [ofHom]
    erw [← F.μ_lu h X, ← B.mulRight_comp_assoc, Iso.inv_hom_id]
    simp [Collage.mulRight]
    rfl
  · refine Iso.ext (NatTrans.ext (funext fun X ↦ (F.app i j h).map_injective ?_))
    erw [(ofHom F).map_ruApp h X, Iso.inv_comp_eq]
    dsimp only [ofHom]
    erw [← F.μ_ru h X, ← B.mulLeft_comp_assoc, Iso.inv_hom_id]
    simp [Collage.mulLeft]
    rfl

/-- Restriction along a monotone map of points. -/
def restrict (f : Q →o P) : CollageSource (B.restrict f) where
  hom i j h := T.hom (f i) (f j) (f.monotone h)
  app i j h := T.app (f i) (f j) (f.monotone h)
  cocontinuous _ _ _ := T.cocontinuous _ _ _
  isEquivalence _ _ _ := T.isEquivalence _ _ _
  comp h h' := T.comp (f.monotone h) (f.monotone h')
  unit i := T.unit (f i)
  μ h h' := T.μ (f.monotone h) (f.monotone h')
  ε i := T.ε (f i)
  μ_naturality_left h h' := T.μ_naturality_left (f.monotone h) (f.monotone h')
  μ_naturality_right h h' := T.μ_naturality_right (f.monotone h) (f.monotone h')

end CollageSource

end BraidedDualizability.BrTensModel

end
