import Canon.PrTensor.Presentation.Proofs.Model.InterchangeCollage
import Canon.PrTensor.Presentation.Proofs.Model.CollageHom
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Products of morphisms between products of collages

Given two products of collages which are Deligne–Kelly products on cells with pairs as bases,
every pair of morphisms between the factors has a product: a morphism between the targets with a
comparison on pure tensors that is compatible with interchange and units. All coherence is tested
on pure tensors.

## Main definitions

* `BraidedDualizability.TensModel.CollageProductHom`: a product of two morphisms of collages.

## Main results

* `BraidedDualizability.TensModel.CollageProductHom.exists_hom`: products of morphisms exist.
-/

noncomputable section

open Canon CategoryTheory Limits
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C A' B' C' : Collage k P}

/-- A morphism `H` of collages is a product of `F` and `G` along two products of collages. -/
structure CollageProductHom (Φ : CollageProduct A B C) (Φ' : CollageProduct A' B' C')
    (F : CollageHom A A') (G : CollageHom B B') (H : CollageHom C C') where
  /-- The comparison of products. -/
  iso : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
    Φ'.obj h ((F.app i j h).obj X) ((G.app i j h).obj Y) ≅ (H.app i j h).obj (Φ.obj h X Y)
  /-- It is natural. -/
  iso_naturality : ∀ {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell i j h} (g : Y ⟶ Y'),
    Φ'.map h ((F.app i j h).map f) ((G.app i j h).map g) ≫ (iso h X' Y').hom =
      (iso h X Y).hom ≫ (H.app i j h).map (Φ.map h f g)
  /-- It commutes with composition. -/
  iso_comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h) (Y : B.Cell i j h)
    (X' : A.Cell j l h') (Y' : B.Cell j l h'),
    (Φ'.interchange h h' _ _ _ _).hom ≫
        Φ'.map (h.trans h') (F.μ h h' X X').hom (G.μ h h' Y Y').hom ≫ (iso (h.trans h') _ _).hom =
      C'.mulHom h h' (iso h X Y).hom (iso h' X' Y').hom ≫ (H.μ h h' _ _).hom ≫
        (H.app i l (h.trans h')).map (Φ.interchange h h' X Y X' Y').hom
  /-- It respects units. -/
  iso_unit : ∀ i,
    (Φ'.unitIso i).hom ≫ Φ'.map le_rfl (F.ε i).hom (G.ε i).hom ≫ (iso le_rfl _ _).hom =
      (H.ε i).hom ≫ (H.app i i le_rfl).map (Φ.unitIso i).hom

namespace CollageProductHom

variable {Φ : CollageProduct A B C} {Φ' : CollageProduct A' B' C'}

variable (Φ Φ') in
/-- Functors and comparisons from which a product of two morphisms is made. -/
structure Frame (F : CollageHom A A') (G : CollageHom B B') where
  /-- The functors. -/
  app : ∀ i j h, C.Cell i j h ⥤ C'.Cell i j h
  cocontinuous : ∀ i j h, IsCocontinuousLinear k (app i j h)
  /-- The value on a product. -/
  c : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
    (app i j h).obj (Φ.obj h X Y) ≅ Φ'.obj h ((F.app i j h).obj X) ((G.app i j h).obj Y)
  c_naturality : ∀ {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell i j h} (g : Y ⟶ Y'),
    (app i j h).map (Φ.map h f g) ≫ (c h X' Y').hom =
      (c h X Y).hom ≫ Φ'.map h ((F.app i j h).map f) ((G.app i j h).map g)
  /-- The comparison for composition. -/
  μ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : C.Cell i j h) (Y : C.Cell j l h'),
    C'.mul h h' ((app i j h).obj X) ((app j l h').obj Y) ≅
      (app i l (h.trans h')).obj (C.mul h h' X Y)
  μ_left : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : C.Cell i j h} (f : X ⟶ X')
    (Y : C.Cell j l h'),
    C'.mulRight h h' ((app i j h).map f) ((app j l h').obj Y) ≫ (μ h h' X' Y).hom =
      (μ h h' X Y).hom ≫ (app i l (h.trans h')).map (C.mulRight h h' f Y)
  μ_right : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : C.Cell i j h) {Y Y' : C.Cell j l h'}
    (g : Y ⟶ Y'),
    C'.mulLeft h h' ((app i j h).obj X) ((app j l h').map g) ≫ (μ h h' X Y').hom =
      (μ h h' X Y).hom ≫ (app i l (h.trans h')).map (C.mulLeft h h' X g)
  μ_c : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h) (Y : B.Cell i j h)
    (X' : A.Cell j l h') (Y' : B.Cell j l h'),
    (μ h h' (Φ.obj h X Y) (Φ.obj h' X' Y')).hom ≫
        (app i l (h.trans h')).map (Φ.interchange h h' X Y X' Y').hom ≫
          (c (h.trans h') (A.mul h h' X X') (B.mul h h' Y Y')).hom =
      C'.mulHom h h' (c h X Y).hom (c h' X' Y').hom ≫ (Φ'.interchange h h' _ _ _ _).hom ≫
        Φ'.map (h.trans h') (F.μ h h' X X').hom (G.μ h h' Y Y').hom
  /-- The comparison for units. -/
  ε : ∀ i, C'.unit i ≅ (app i i le_rfl).obj (C.unit i)
  ε_c : ∀ i, (ε i).hom ≫ (app i i le_rfl).map (Φ.unitIso i).hom ≫
      (c le_rfl (A.unit i) (B.unit i)).hom =
    (Φ'.unitIso i).hom ≫ Φ'.map le_rfl (F.ε i).hom (G.ε i).hom

namespace Frame

variable {F : CollageHom A A'} {G : CollageHom B B'} (D : Frame Φ Φ' F G)

theorem μ_assoc_obj {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (X₁ : A.Cell i j h)
    (Y₁ : B.Cell i j h) (X₂ : A.Cell j l h') (Y₂ : B.Cell j l h') (X₃ : A.Cell l p h'')
    (Y₃ : B.Cell l p h'') :
    C'.mulRight (h.trans h') h'' (D.μ h h' (Φ.obj h X₁ Y₁) (Φ.obj h' X₂ Y₂)).hom
          ((D.app l p h'').obj (Φ.obj h'' X₃ Y₃)) ≫
        (D.μ (h.trans h') h'' _ (Φ.obj h'' X₃ Y₃)).hom ≫
          (D.app i p _).map (C.assoc h h' h'' _ _ _).hom =
      (C'.assoc h h' h'' _ _ _).hom ≫
        C'.mulLeft h (h'.trans h'') ((D.app i j h).obj (Φ.obj h X₁ Y₁))
          (D.μ h' h'' (Φ.obj h' X₂ Y₂) (Φ.obj h'' X₃ Y₃)).hom ≫
            (D.μ h (h'.trans h'') _ _).hom := by
  rw [← cancel_mono ((D.app i p _).map (C.mulLeft h (h'.trans h'') (Φ.obj h X₁ Y₁)
      (Φ.interchange h' h'' X₂ Y₂ X₃ Y₃).hom) ≫
    (D.app i p _).map (Φ.interchange h (h'.trans h'') X₁ Y₁ _ _).hom ≫ (D.c _ _ _).hom)]
  simp only [Category.assoc]
  -- the left hand side
  rw [← Functor.map_comp_assoc (D.app i p _) (C.assoc h h' h'' _ _ _).hom,
    ← Functor.map_comp_assoc, Category.assoc, ← Φ.interchange_assoc, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ _ ≫ _ ≫ (D.app i p _).map (Φ.map _ _ _) ≫ _ = _
  rw [D.c_naturality, ← reassoc_of% D.μ_left, reassoc_of% D.μ_c, ← C'.mulRight_comp_assoc]
  -- the right hand side
  rw [← reassoc_of% D.μ_right, D.μ_c, ← C'.mulLeft_comp_assoc]
  unfold Collage.mulHom
  simp only [Category.assoc]
  rw [← C'.mulRight_comp_assoc, reassoc_of% C'.exchange h (h'.trans h''),
    ← C'.mulLeft_comp_assoc]
  simp only [Category.assoc, D.μ_c]
  rw [C'.mulRight_comp_assoc, C'.mulRight_comp_assoc, C'.mulLeft_comp_assoc,
    C'.mulLeft_comp_assoc, ← reassoc_of% C'.exchange (h.trans h') h'',
    ← reassoc_of% C'.exchange (h.trans h') h'']
  have n₁ : ∀ {X X' : A'.Cell i l (h.trans h')} (f : X ⟶ X') {Y Y' : B'.Cell i l (h.trans h')}
      (g : Y ⟶ Y') (U : A'.Cell l p h'') (V : B'.Cell l p h''),
      C'.mulRight (h.trans h') h'' (Φ'.map (h.trans h') f g) (Φ'.obj h'' U V) ≫
          (Φ'.interchange (h.trans h') h'' X' Y' U V).hom =
        (Φ'.interchange (h.trans h') h'' X Y U V).hom ≫ Φ'.map ((h.trans h').trans h'')
          (A'.mulRight (h.trans h') h'' f U) (B'.mulRight (h.trans h') h'' g V) :=
    fun {X X'} f {Y Y'} g U V => Φ'.interchange_naturality_left (x := (X, Y)) (x' := (X', Y'))
      (h.trans h') h'' (f ×ₘ g) (U, V)
  have n₂ : ∀ {X X' : A'.Cell j p (h'.trans h'')} (f : X ⟶ X')
      {Y Y' : B'.Cell j p (h'.trans h'')} (g : Y ⟶ Y') (U : A'.Cell i j h) (V : B'.Cell i j h),
      C'.mulLeft h (h'.trans h'') (Φ'.obj h U V) (Φ'.map (h'.trans h'') f g) ≫
          (Φ'.interchange h (h'.trans h'') U V X' Y').hom =
        (Φ'.interchange h (h'.trans h'') U V X Y).hom ≫ Φ'.map (h.trans (h'.trans h''))
          (A'.mulLeft h (h'.trans h'') U f) (B'.mulLeft h (h'.trans h'') V g) :=
    fun {X X'} f {Y Y'} g U V => Φ'.interchange_naturality_right (y := (X, Y)) (y' := (X', Y'))
      h (h'.trans h'') (U, V) (f ×ₘ g)
  rw [reassoc_of% n₁, reassoc_of% n₂]
  rw [Φ'.map_comp, Φ'.map_comp, F.μ_assoc, G.μ_assoc]
  simp only [← Φ'.map_comp]
  have e := Φ'.interchange_assoc h h' h'' ((F.app i j h).obj X₁) ((G.app i j h).obj Y₁)
    ((F.app j l h').obj X₂) ((G.app j l h').obj Y₂) ((F.app l p h'').obj X₃)
    ((G.app l p h'').obj Y₃)
  change _ ≫ _ ≫ Φ'.map _ _ _ = _ at e
  rw [reassoc_of% e]
  have n := C'.assoc_naturality h h' h'' (D.c h X₁ Y₁).hom (D.c h' X₂ Y₂).hom (D.c h'' X₃ Y₃).hom
  simp only [Collage.mulHom, Category.assoc] at n
  exact (reassoc_of% n) _

theorem μ_lu_obj {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) :
    C'.mulRight le_rfl h (D.ε i).hom ((D.app i j h).obj (Φ.obj h X Y)) ≫
        (D.μ le_rfl h (C.unit i) (Φ.obj h X Y)).hom ≫
          (D.app i j h).map (C.lu h (Φ.obj h X Y)).hom =
      (C'.lu h ((D.app i j h).obj (Φ.obj h X Y))).hom := by
  rw [← cancel_mono (D.c h X Y).hom, ← C'.lu_naturality, Category.assoc, Category.assoc,
    ← Φ.interchange_lu, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ _ ≫ _ ≫ (D.app i j h).map (Φ.map h _ _) ≫ _ = _
  rw [D.c_naturality, ← reassoc_of% D.μ_left, reassoc_of% D.μ_c, ← C'.mulRight_comp_assoc]
  unfold Collage.mulHom
  simp only [Category.assoc]
  rw [← C'.mulRight_comp_assoc, Category.assoc, D.ε_c, ← reassoc_of% C'.exchange,
    C'.mulRight_comp_assoc]
  have n : ∀ {X₁ X₂ : A'.Cell i i le_rfl} (f : X₁ ⟶ X₂) {Y₁ Y₂ : B'.Cell i i le_rfl}
      (g : Y₁ ⟶ Y₂) (U : A'.Cell i j h) (V : B'.Cell i j h),
      C'.mulRight le_rfl h (Φ'.map le_rfl f g) (Φ'.obj h U V) ≫
          (Φ'.interchange le_rfl h X₂ Y₂ U V).hom =
        (Φ'.interchange le_rfl h X₁ Y₁ U V).hom ≫
          Φ'.map h (A'.mulRight le_rfl h f U) (B'.mulRight le_rfl h g V) :=
    fun {X₁ X₂} f {Y₁ Y₂} g U V => Φ'.interchange_naturality_left (x := (X₁, Y₁))
      (x' := (X₂, Y₂)) le_rfl h (f ×ₘ g) (U, V)
  rw [reassoc_of% n]
  rw [Φ'.map_comp, Φ'.map_comp, F.μ_lu, G.μ_lu]
  exact congrArg (_ ≫ ·) (Φ'.interchange_lu h _ _)

theorem μ_ru_obj {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) :
    C'.mulLeft h le_rfl ((D.app i j h).obj (Φ.obj h X Y)) (D.ε j).hom ≫
        (D.μ h le_rfl (Φ.obj h X Y) (C.unit j)).hom ≫
          (D.app i j h).map (C.ru h (Φ.obj h X Y)).hom =
      (C'.ru h ((D.app i j h).obj (Φ.obj h X Y))).hom := by
  rw [← cancel_mono (D.c h X Y).hom, ← C'.ru_naturality, Category.assoc, Category.assoc,
    ← Φ.interchange_ru, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ _ ≫ _ ≫ (D.app i j h).map (Φ.map h _ _) ≫ _ = _
  rw [D.c_naturality, ← reassoc_of% D.μ_right, reassoc_of% D.μ_c, ← C'.mulLeft_comp_assoc]
  unfold Collage.mulHom
  simp only [Category.assoc]
  rw [reassoc_of% C'.exchange, ← C'.mulLeft_comp_assoc, Category.assoc, D.ε_c,
    C'.mulLeft_comp_assoc]
  have n : ∀ {X₁ X₂ : A'.Cell j j le_rfl} (f : X₁ ⟶ X₂) {Y₁ Y₂ : B'.Cell j j le_rfl}
      (g : Y₁ ⟶ Y₂) (U : A'.Cell i j h) (V : B'.Cell i j h),
      C'.mulLeft h le_rfl (Φ'.obj h U V) (Φ'.map le_rfl f g) ≫
          (Φ'.interchange h le_rfl U V X₂ Y₂).hom =
        (Φ'.interchange h le_rfl U V X₁ Y₁).hom ≫
          Φ'.map h (A'.mulLeft h le_rfl U f) (B'.mulLeft h le_rfl V g) :=
    fun {X₁ X₂} f {Y₁ Y₂} g U V => Φ'.interchange_naturality_right (y := (X₁, Y₁))
      (y' := (X₂, Y₂)) h le_rfl (U, V) (f ×ₘ g)
  rw [reassoc_of% n]
  rw [Φ'.map_comp, Φ'.map_comp, F.μ_ru, G.μ_ru]
  exact congrArg (_ ≫ ·) (Φ'.interchange_ru h _ _)

theorem c_inv_naturality {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell i j h} (g : Y ⟶ Y') :
    Φ'.map h ((F.app i j h).map f) ((G.app i j h).map g) ≫ (D.c h X' Y').inv =
      (D.c h X Y).inv ≫ (D.app i j h).map (Φ.map h f g) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (D.c_naturality h f g).symm

/-- The morphism of collages made from a frame. -/
def toHom (hb : ∀ i j h, IsBase k (Φ.pairs i j h))
    (he : ∀ i, (D.app i i le_rfl).IsEquivalence) : CollageHom C C' where
  app := D.app
  cocontinuous := D.cocontinuous
  isEquivalence := he
  μ := D.μ
  ε := D.ε
  μ_naturality_left := D.μ_left
  μ_naturality_right := D.μ_right
  μ_assoc {i j l p} h h' h'' X Y Z := by
    refine (hb i j h).app_eq
      ((D.cocontinuous i j h).comp
        ((C'.cocontinuous_right h h' ((D.app j l h').obj Y)).comp
          (C'.cocontinuous_right (h.trans h') h'' ((D.app l p h'').obj Z))))
      ((C.cocontinuous_right h (h'.trans h'') (C.mul h' h'' Y Z)).comp
        (D.cocontinuous i p _))
      (fun X => C'.mulRight (h.trans h') h'' (D.μ h h' X Y).hom ((D.app l p h'').obj Z) ≫
        (D.μ (h.trans h') h'' (C.mul h h' X Y) Z).hom ≫
          (D.app i p _).map (C.assoc h h' h'' X Y Z).hom)
      (fun X => (C'.assoc h h' h'' _ _ _).hom ≫ C'.mulLeft h (h'.trans h'') ((D.app i j h).obj X)
          (D.μ h' h'' Y Z).hom ≫ (D.μ h (h'.trans h'') X (C.mul h' h'' Y Z)).hom)
      (fun {X X'} f => ?_) (fun {X X'} f => ?_) (fun x => ?_) X
    · change C'.mulRight _ _ (C'.mulRight h h' ((D.app i j h).map f) _) _ ≫ _ =
        (_ ≫ _ ≫ _) ≫ (D.app i p _).map (C.mulRight h (h'.trans h'') f _)
      rw [← C'.mulRight_comp_assoc, D.μ_left, C'.mulRight_comp_assoc, reassoc_of% D.μ_left]
      simp only [Category.assoc, ← Functor.map_comp]
      exact congrArg (fun t => _ ≫ _ ≫ (D.app i p _).map t)
        (C.assoc_naturality_left h h' h'' f Y Z)
    · change C'.mulRight _ _ (C'.mulRight h h' ((D.app i j h).map f) _) _ ≫ _ =
        (_ ≫ _ ≫ _) ≫ (D.app i p _).map (C.mulRight h (h'.trans h'') f _)
      erw [reassoc_of% C'.assoc_naturality_left h h' h'']
      rw [← reassoc_of% C'.exchange]
      simp only [Category.assoc, D.μ_left]
    refine (hb j l h').app_eq
      ((D.cocontinuous j l h').comp ((C'.cocontinuous_left h h' _).comp
        (C'.cocontinuous_right (h.trans h') h'' ((D.app l p h'').obj Z))))
      ((C.cocontinuous_right h' h'' Z).comp
        ((C.cocontinuous_left h (h'.trans h'') ((Φ.pairs i j h).obj x)).comp
          (D.cocontinuous i p _)))
      (fun Y => C'.mulRight (h.trans h') h'' (D.μ h h' _ Y).hom ((D.app l p h'').obj Z) ≫
        (D.μ (h.trans h') h'' (C.mul h h' ((Φ.pairs i j h).obj x) Y) Z).hom ≫
          (D.app i p _).map (C.assoc h h' h'' _ Y Z).hom)
      (fun Y => (C'.assoc h h' h'' _ _ _).hom ≫ C'.mulLeft h (h'.trans h'') _
          (D.μ h' h'' Y Z).hom ≫ (D.μ h (h'.trans h'') _ (C.mul h' h'' Y Z)).hom)
      (fun {Y Y'} g => ?_) (fun {Y Y'} g => ?_) (fun y => ?_) Y
    · change C'.mulRight _ _ (C'.mulLeft h h' _ ((D.app j l h').map g)) _ ≫ _ =
        (_ ≫ _ ≫ _) ≫ (D.app i p _).map (C.mulLeft h (h'.trans h'') _ (C.mulRight h' h'' g Z))
      rw [← C'.mulRight_comp_assoc, D.μ_right, C'.mulRight_comp_assoc, reassoc_of% D.μ_left]
      simp only [Category.assoc, ← Functor.map_comp]
      exact congrArg (fun t => _ ≫ _ ≫ (D.app i p _).map t)
        (C.assoc_naturality_middle h h' h'' _ g Z)
    · change C'.mulRight _ _ (C'.mulLeft h h' _ ((D.app j l h').map g)) _ ≫ _ =
        (_ ≫ _ ≫ _) ≫ (D.app i p _).map (C.mulLeft h (h'.trans h'') _ (C.mulRight h' h'' g Z))
      erw [reassoc_of% C'.assoc_naturality_middle h h' h'']
      rw [← C'.mulLeft_comp_assoc, D.μ_left, C'.mulLeft_comp_assoc, D.μ_right]
      simp only [Category.assoc]
    refine (hb l p h'').app_eq
      ((D.cocontinuous l p h'').comp (C'.cocontinuous_left (h.trans h') h'' _))
      ((C.cocontinuous_left h' h'' ((Φ.pairs j l h').obj y)).comp
        ((C.cocontinuous_left h (h'.trans h'') ((Φ.pairs i j h).obj x)).comp
          (D.cocontinuous i p _)))
      (fun Z => C'.mulRight (h.trans h') h'' (D.μ h h' _ _).hom ((D.app l p h'').obj Z) ≫
        (D.μ (h.trans h') h'' (C.mul h h' ((Φ.pairs i j h).obj x) _) Z).hom ≫
          (D.app i p _).map (C.assoc h h' h'' _ ((Φ.pairs j l h').obj y) Z).hom)
      (fun Z => (C'.assoc h h' h'' _ _ _).hom ≫ C'.mulLeft h (h'.trans h'') _
          (D.μ h' h'' _ Z).hom ≫ (D.μ h (h'.trans h'') _ (C.mul h' h'' _ Z)).hom)
      (fun {Z Z'} e => ?_) (fun {Z Z'} e => ?_) (fun z => ?_) Z
    · change C'.mulLeft (h.trans h') h'' _ ((D.app l p h'').map e) ≫ _ =
        (_ ≫ _ ≫ _) ≫ (D.app i p _).map (C.mulLeft h (h'.trans h'') _ (C.mulLeft h' h'' _ e))
      rw [reassoc_of% C'.exchange, reassoc_of% D.μ_right]
      simp only [Category.assoc, ← Functor.map_comp]
      exact congrArg (fun t => _ ≫ _ ≫ (D.app i p _).map t)
        (C.assoc_naturality_right h h' h'' _ _ e)
    · change C'.mulLeft (h.trans h') h'' _ ((D.app l p h'').map e) ≫ _ =
        (_ ≫ _ ≫ _) ≫ (D.app i p _).map (C.mulLeft h (h'.trans h'') _ (C.mulLeft h' h'' _ e))
      erw [reassoc_of% C'.assoc_naturality_right h h' h'']
      rw [← C'.mulLeft_comp_assoc, D.μ_right, C'.mulLeft_comp_assoc, D.μ_right]
      simp only [Category.assoc]
    exact D.μ_assoc_obj h h' h'' x.1 x.2 y.1 y.2 z.1 z.2
  μ_lu {i j} h X := by
    refine (hb i j h).app_eq
      ((D.cocontinuous i j h).comp (C'.cocontinuous_left le_rfl h (C'.unit i)))
      (D.cocontinuous i j h)
      (fun X => C'.mulRight le_rfl h (D.ε i).hom ((D.app i j h).obj X) ≫
        (D.μ le_rfl h (C.unit i) X).hom ≫ (D.app i j h).map (C.lu h X).hom)
      (fun X => (C'.lu h ((D.app i j h).obj X)).hom)
      (fun {X X'} f => ?_) (fun f => C'.lu_naturality h _)
      (fun x => D.μ_lu_obj h x.1 x.2) X
    change C'.mulLeft le_rfl h (C'.unit i) ((D.app i j h).map f) ≫ _ = _
    rw [reassoc_of% C'.exchange, reassoc_of% D.μ_right]
    simp only [Category.assoc, ← Functor.map_comp, C.lu_naturality]
  μ_ru {i j} h X := by
    refine (hb i j h).app_eq
      ((D.cocontinuous i j h).comp (C'.cocontinuous_right h le_rfl (C'.unit j)))
      (D.cocontinuous i j h)
      (fun X => C'.mulLeft h le_rfl ((D.app i j h).obj X) (D.ε j).hom ≫
        (D.μ h le_rfl X (C.unit j)).hom ≫ (D.app i j h).map (C.ru h X).hom)
      (fun X => (C'.ru h ((D.app i j h).obj X)).hom)
      (fun {X X'} f => ?_) (fun f => C'.ru_naturality h _)
      (fun x => D.μ_ru_obj h x.1 x.2) X
    change C'.mulRight h le_rfl ((D.app i j h).map f) (C'.unit j) ≫ _ = _
    rw [← reassoc_of% C'.exchange, reassoc_of% D.μ_left]
    simp only [Category.assoc, ← Functor.map_comp, C.ru_naturality]

end Frame

variable (hD : ∀ i j h, IsDeligneKellyProduct k (Φ.functor i j h))
  (hb : ∀ i j h, IsBase k (Φ.pairs i j h))
  (hD' : ∀ i j h, IsDeligneKellyProduct k (Φ'.functor i j h))
  (hb' : ∀ i j h, IsBase k (Φ'.pairs i j h))
  (F : CollageHom A A') (G : CollageHom B B')

/-- Restricted to pairs of cells, the functors of a product are determined up to isomorphism. -/
theorem exists_app (Ψ : CollageProduct A' B' C') {i j : P} (h : i ≤ j)
    (hD : IsDeligneKellyProduct k (Φ.functor i j h)) {S : A.Cell i j h ⥤ A'.Cell i j h}
    {S' : B.Cell i j h ⥤ B'.Cell i j h} (hS : IsCocontinuousLinear k S)
    (hS' : IsCocontinuousLinear k S') :
    ∃ T : C.Cell i j h ⥤ C'.Cell i j h, IsCocontinuousLinear k T ∧
      ∃ c : ∀ X Y, T.obj (Φ.obj h X Y) ≅ Ψ.obj h (S.obj X) (S'.obj Y),
        ∀ {X X'} (f : X ⟶ X') {Y Y'} (g : Y ⟶ Y'), T.map (Φ.map h f g) ≫ (c X' Y').hom =
          (c X Y).hom ≫ Ψ.map h (S.map f) (S'.map g) := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hD.exists_functor
    (S ⋙ Ψ.functor i j h ⋙ (Functor.whiskeringLeft _ _ (C'.Cell i j h)).obj S')
    ⟨fun X => hS'.comp (Ψ.cocontinuous_left i j h _),
      fun Y => hS.comp (Ψ.cocontinuous_right i j h (S'.obj Y))⟩
  refine ⟨T, hT, fun X Y => (e.app X).app Y, fun {X X'} f {Y Y'} g => ?_⟩
  have e₁ : T.map (((Φ.functor i j h).map f).app Y) ≫ (e.hom.app X').app Y =
      (e.hom.app X).app Y ≫ ((Ψ.functor i j h).map (S.map f)).app (S'.obj Y) :=
    congr_app (e.hom.naturality f) Y
  have e₂ : T.map (((Φ.functor i j h).obj X').map g) ≫ (e.hom.app X').app Y' =
      (e.hom.app X').app Y ≫ ((Ψ.functor i j h).obj (S.obj X')).map (S'.map g) :=
    (e.hom.app X').naturality g
  change T.map (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
  rw [Functor.map_comp, Category.assoc]
  exact (congrArg (_ ≫ ·) e₂).trans ((reassoc_of% e₁) _)

include hD hb in
theorem nonempty_frame : Nonempty (Frame Φ Φ' F G) := by
  choose T hT c hc using fun i j h => exists_app (Φ := Φ) Φ' h (hD i j h)
    (F.cocontinuous i j h) (G.cocontinuous i j h)
  -- the comparison of composition on pairs
  let θ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : A.Cell i j h × B.Cell i j h)
      (y : A.Cell j l h' × B.Cell j l h'),
      C'.mul h h' ((T i j h).obj ((Φ.pairs i j h).obj x))
          ((T j l h').obj ((Φ.pairs j l h').obj y)) ≅
        (T i l (h.trans h')).obj (C.mul h h' ((Φ.pairs i j h).obj x) ((Φ.pairs j l h').obj y)) :=
    fun {i j l} h h' x y =>
      ((C'.comp h h').mapIso (c i j h x.1 x.2)).app _ ≪≫
        ((C'.comp h h').obj _).mapIso (c j l h' y.1 y.2) ≪≫ Φ'.interchange h h' _ _ _ _ ≪≫
      (Φ'.pairs i l (h.trans h')).mapIso
        (Iso.prod (F.μ h h' x.1 y.1) (G.μ h h' x.2 y.2)) ≪≫
      (c i l (h.trans h') (A.mul h h' x.1 y.1) (B.mul h h' x.2 y.2)).symm ≪≫
      (T i l (h.trans h')).mapIso (Φ.interchange h h' x.1 x.2 y.1 y.2).symm
  have hθ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : A.Cell i j h × B.Cell i j h)
      (y : A.Cell j l h' × B.Cell j l h'),
      (θ h h' x y).hom ≫ (T i l (h.trans h')).map (Φ.interchange h h' x.1 x.2 y.1 y.2).hom ≫
          (c i l (h.trans h') (A.mul h h' x.1 y.1) (B.mul h h' x.2 y.2)).hom =
        C'.mulHom h h' (c i j h x.1 x.2).hom (c j l h' y.1 y.2).hom ≫
          (Φ'.interchange h h' _ _ _ _).hom ≫
            Φ'.map (h.trans h') (F.μ h h' x.1 y.1).hom (G.μ h h' x.2 y.2).hom :=
    fun {i j l} h h' x y => by
      change (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _) ≫ _ = (_ ≫ _) ≫ _
      simp only [Category.assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
      simp
      rfl
  have θnat : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) {x x' : A.Cell i j h × B.Cell i j h}
      (f : x ⟶ x') {y y' : A.Cell j l h' × B.Cell j l h'} (g : y ⟶ y'),
      C'.mulHom h h' ((T i j h).map ((Φ.pairs i j h).map f))
          ((T j l h').map ((Φ.pairs j l h').map g)) ≫ (θ h h' x' y').hom =
        (θ h h' x y).hom ≫ (T i l (h.trans h')).map
          (C.mulHom h h' ((Φ.pairs i j h).map f) ((Φ.pairs j l h').map g)) := by
    intro i j l h h' x x' f y y' g
    change C'.mulHom h h' ((T i j h).map (Φ.map h f.1 f.2)) ((T j l h').map (Φ.map h' g.1 g.2)) ≫
        _ = _ ≫ (T i l _).map (C.mulHom h h' (Φ.map h f.1 f.2) (Φ.map h' g.1 g.2))
    rw [← cancel_mono ((T i l (h.trans h')).map (Φ.interchange h h' x'.1 x'.2 y'.1 y'.2).hom ≫
      (c i l (h.trans h') (A.mul h h' x'.1 y'.1) (B.mul h h' x'.2 y'.2)).hom)]
    simp only [Category.assoc]
    rw [hθ, ← Functor.map_comp_assoc, Φ.interchange_naturality, Functor.map_comp_assoc,
      hc, reassoc_of% hθ, C'.mulHom_comp_assoc, hc, hc, ← C'.mulHom_comp_assoc,
      reassoc_of% Φ'.interchange_naturality, Φ'.map_comp, Φ'.map_comp, F.μ_naturality,
      G.μ_naturality]
  choose μ hμ using fun (i j l : P) (h : i ≤ j) (h' : j ≤ l) =>
    exists_restrictBoth_natIso (hb i j h) (hb j l h')
      (T := T i j h ⋙ C'.comp h h' ⋙ (Functor.whiskeringLeft _ _ _).obj (T j l h'))
      (T' := C.comp h h' ⋙ (Functor.whiskeringRight _ _ _).obj (T i l (h.trans h')))
      ⟨fun Z => (hT j l h').comp (C'.cocontinuous_left h h' _),
        fun W => (hT i j h).comp (C'.cocontinuous_right h h' ((T j l h').obj W))⟩
      ⟨fun Z => (C.cocontinuous_left h h' Z).comp (hT i l _),
        fun W => (C.cocontinuous_right h h' W).comp (hT i l _)⟩
      (NatIso.ofComponents (fun x => NatIso.ofComponents (θ h h' x)
        fun {y y'} g => by
          simpa [C'.mulHom_id_left, C.mulHom_id_left] using θnat h h' (𝟙 x) g)
        fun {x x'} f => NatTrans.ext (funext fun y => by
          have e := θnat h h' f (𝟙 y)
          rw [(Φ.pairs j l h').map_id, (T j l h').map_id, C'.mulHom_id_right,
            C.mulHom_id_right] at e
          exact e))
  refine ⟨{
    app := T
    cocontinuous := hT
    c := fun {i j} h X Y => c i j h X Y
    c_naturality := fun {i j} h {X X'} f {Y Y'} g => hc i j h f g
    μ := fun {i j l} h h' X Y => ((μ i j l h h').app X).app Y
    μ_left := fun {i j l} h h' {X X'} f Y => congr_app ((μ i j l h h').hom.naturality f) Y
    μ_right := fun {i j l} h h' X {Y Y'} g => ((μ i j l h h').hom.app X).naturality g
    μ_c := fun {i j l} h h' X Y X' Y' => by
      refine (congrArg (· ≫ _) (hμ i j l h h' (X, Y) (X', Y'))).trans ?_
      exact hθ h h' (X, Y) (X', Y')
    ε := fun i => Φ'.unitIso i ≪≫ (Φ'.pairs i i le_rfl).mapIso (Iso.prod (F.ε i) (G.ε i)) ≪≫
      (c i i le_rfl (A.unit i) (B.unit i)).symm ≪≫ (T i i le_rfl).mapIso (Φ.unitIso i).symm
    ε_c := fun i => ?_ }⟩
  change (_ ≫ _ ≫ _ ≫ _) ≫ _ = _
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  simp
  rfl

include hb hD' hb' in
theorem isEquivalence_app (D : Frame Φ Φ' F G) (i : P) :
    (D.app i i le_rfl).IsEquivalence := by
  have := F.isEquivalence i
  have := G.isEquivalence i
  let eF := (F.app i i le_rfl).asEquivalence
  let eG := (G.app i i le_rfl).asEquivalence
  have hF : IsCocontinuousLinear k eF.inverse := by
    have : eF.functor.Additive := (F.cocontinuous i i le_rfl).additive
    have : eF.functor.Linear k := (F.cocontinuous i i le_rfl).linear
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have hG : IsCocontinuousLinear k eG.inverse := by
    have : eG.functor.Additive := (G.cocontinuous i i le_rfl).additive
    have : eG.functor.Linear k := (G.cocontinuous i i le_rfl).linear
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨K, hK, e, he⟩ := exists_app (Φ := Φ') Φ le_rfl (hD' i i le_rfl) hF hG
  have hone : ∀ (E : Collage k P), IsCocontinuousLinear k (𝟭 (E.Cell i i le_rfl)) := fun E =>
    ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨u, -⟩ := (hb i i le_rfl).exists_natIso (hone C) ((D.cocontinuous i i le_rfl).comp hK)
    (NatIso.ofComponents (fun x => (Φ.pairs i i le_rfl).mapIso
        (Iso.prod (eF.unitIso.app x.1) (eG.unitIso.app x.2)) ≪≫ (e _ _).symm ≪≫
          (K.mapIso (D.c le_rfl x.1 x.2)).symm) fun {x y} f => by
      have h₁ : Φ.map le_rfl (eF.unit.app x.1) (eG.unit.app x.2) ≫
            Φ.map le_rfl (eF.inverse.map ((F.app i i le_rfl).map f.1))
              (eG.inverse.map ((G.app i i le_rfl).map f.2)) =
          Φ.map le_rfl f.1 f.2 ≫ Φ.map le_rfl (eF.unit.app y.1) (eG.unit.app y.2) := by
        refine (Φ.map_comp le_rfl _ _ _ _).trans (Eq.trans ?_ (Φ.map_comp le_rfl _ _ _ _).symm)
        exact congrArg₂ (fun a b => Φ.map le_rfl a b) (eF.unit.naturality f.1).symm
          (eG.unit.naturality f.2).symm
      have h₂ : (e _ _).inv ≫ K.map (Φ'.map le_rfl ((F.app i i le_rfl).map f.1)
            ((G.app i i le_rfl).map f.2)) =
          Φ.map le_rfl (eF.inverse.map ((F.app i i le_rfl).map f.1))
              (eG.inverse.map ((G.app i i le_rfl).map f.2)) ≫ (e _ _).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact he _ _
      have h₃ : K.map (D.c le_rfl x.1 x.2).inv ≫
            K.map ((D.app i i le_rfl).map (Φ.map le_rfl f.1 f.2)) =
          K.map (Φ'.map le_rfl ((F.app i i le_rfl).map f.1) ((G.app i i le_rfl).map f.2)) ≫
            K.map (D.c le_rfl y.1 y.2).inv := by
        rw [← Functor.map_comp, ← Functor.map_comp, D.c_inv_naturality]
      exact ((CommSq.mk h₁).horiz_comp ((CommSq.mk h₂).horiz_comp (CommSq.mk h₃))).w.symm)
  obtain ⟨v, -⟩ := (hb' i i le_rfl).exists_natIso (hK.comp (D.cocontinuous i i le_rfl))
    (hone C')
    (NatIso.ofComponents (fun x => (D.app i i le_rfl).mapIso (e x.1 x.2) ≪≫ D.c le_rfl _ _ ≪≫
        (Φ'.pairs i i le_rfl).mapIso
          (Iso.prod (eF.counitIso.app x.1) (eG.counitIso.app x.2))) fun {x y} f => by
      have h₁ : (D.app i i le_rfl).map (e x.1 x.2).hom ≫
            (D.app i i le_rfl).map
              (Φ.map le_rfl (eF.inverse.map f.1) (eG.inverse.map f.2)) =
          (D.app i i le_rfl).map (K.map (Φ'.map le_rfl f.1 f.2)) ≫
            (D.app i i le_rfl).map (e y.1 y.2).hom := by
        rw [← Functor.map_comp, ← Functor.map_comp, he]
      have h₂ : (D.c le_rfl _ _).hom ≫ Φ'.map le_rfl ((F.app i i le_rfl).map (eF.inverse.map f.1))
            ((G.app i i le_rfl).map (eG.inverse.map f.2)) =
          (D.app i i le_rfl).map (Φ.map le_rfl (eF.inverse.map f.1) (eG.inverse.map f.2)) ≫
            (D.c le_rfl _ _).hom :=
        (D.c_naturality le_rfl _ _).symm
      have h₃ : Φ'.map le_rfl (eF.counit.app x.1) (eG.counit.app x.2) ≫
            Φ'.map le_rfl f.1 f.2 =
          Φ'.map le_rfl ((F.app i i le_rfl).map (eF.inverse.map f.1))
            ((G.app i i le_rfl).map (eG.inverse.map f.2)) ≫
              Φ'.map le_rfl (eF.counit.app y.1) (eG.counit.app y.2) := by
        refine (Φ'.map_comp le_rfl _ _ _ _).trans (Eq.trans ?_ (Φ'.map_comp le_rfl _ _ _ _).symm)
        exact congrArg₂ (fun a b => Φ'.map le_rfl a b) (eF.counit.naturality f.1).symm
          (eG.counit.naturality f.2).symm
      exact ((CommSq.mk h₁).horiz_comp ((CommSq.mk h₂).horiz_comp (CommSq.mk h₃))).w.symm)
  exact (CategoryTheory.Equivalence.mk (D.app i i le_rfl) K u v).isEquivalence_functor

include hD hb hD' hb' in
/-- Two morphisms of collages have a product along Deligne products. -/
theorem exists_hom : ∃ H : CollageHom C C', Nonempty (CollageProductHom Φ Φ' F G H) := by
  obtain ⟨D⟩ := nonempty_frame (Φ' := Φ') hD hb F G
  refine ⟨D.toHom hb (isEquivalence_app hb hD' hb' F G D), ⟨{
    iso := fun h X Y => (D.c h X Y).symm
    iso_naturality := fun {i j} h {X X'} f {Y Y'} g => ?_
    iso_comp := fun {i j l} h h' X Y X' Y' => ?_
    iso_unit := fun i => ?_ }⟩⟩
  · exact D.c_inv_naturality h f g
  · change _ ≫ _ ≫ (D.c (h.trans h') _ _).inv =
      C'.mulHom h h' (D.c h X Y).inv (D.c h' X' Y').inv ≫ (D.μ h h' _ _).hom ≫
        (D.app i l (h.trans h')).map (Φ.interchange h h' X Y X' Y').hom
    rw [← cancel_mono (D.c (h.trans h') (A.mul h h' X X') (B.mul h h' Y Y')).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [D.μ_c h h' X Y X' Y', C'.mulHom_comp_assoc, Iso.inv_hom_id, Iso.inv_hom_id, C'.mulHom_id,
      Category.id_comp]
  · change (Φ'.unitIso i).hom ≫ Φ'.map le_rfl (F.ε i).hom (G.ε i).hom ≫
        (D.c le_rfl (A.unit i) (B.unit i)).inv =
      (D.ε i).hom ≫ (D.app i i le_rfl).map (Φ.unitIso i).hom
    rw [← cancel_mono (D.c le_rfl (A.unit i) (B.unit i)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (D.ε_c i).symm

end CollageProductHom

end BraidedDualizability.TensModel

end
