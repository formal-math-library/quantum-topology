import Canon.PrTensor.Presentation.Proofs.Model.CollageProductAssociator

/-!
# The product collage

Products of the cells of two collages make up a collage, since pentagon and triangle can be
tested on pure tensors; the pure tensors form a product of collages.

## Main definitions

* `BraidedDualizability.TensModel.CollageBases.collage`: the product collage.
* `BraidedDualizability.TensModel.CollageBases.product`: the product into it.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

universe u

open Collage

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B : Collage k P}

namespace CollageBases

variable (D : CollageBases A B) {i j l p q : P}

/-- The pentagon holds on pairs. -/
theorem pentagon_bx (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (e : p ≤ q) (x : Pair A B i j h)
    (y : Pair A B j l h') (z : Pair A B l p h'') (u : Pair A B p q e) :
    D.mulR ((h.trans h').trans h'') e (D.assoc h h' h'' (D.bx h x) (D.bx h' y) (D.bx h'' z)).hom
          (D.bx e u) ≫
        (D.assoc h (h'.trans h'') e (D.bx h x) (D.mul h' h'' (D.bx h' y) (D.bx h'' z))
          (D.bx e u)).hom ≫
          D.mulL h ((h'.trans h'').trans e) (D.bx h x)
            (D.assoc h' h'' e (D.bx h' y) (D.bx h'' z) (D.bx e u)).hom =
      (D.assoc (h.trans h') h'' e (D.mul h h' (D.bx h x) (D.bx h' y)) (D.bx h'' z)
          (D.bx e u)).hom ≫
        (D.assoc h h' (h''.trans e) (D.bx h x) (D.bx h' y)
          (D.mul h'' e (D.bx h'' z) (D.bx e u))).hom := by
  rw [← cancel_mono (D.mulL h ((h'.trans h'').trans e) (D.bx h x)
      (D.mulL h' (h''.trans e) (D.bx h' y) (D.e h'' e z u).hom) ≫
        D.mulL h ((h'.trans h'').trans e) (D.bx h x) (D.e h' (h''.trans e) y _).hom ≫
          (D.e h ((h'.trans h'').trans e) x _).hom)]
  simp only [Category.assoc]
  have hl : D.mulL h ((h'.trans h'').trans e) (D.bx h x)
        (D.assoc h' h'' e (D.bx h' y) (D.bx h'' z) (D.bx e u)).hom ≫
      D.mulL h ((h'.trans h'').trans e) (D.bx h x)
        (D.mulL h' (h''.trans e) (D.bx h' y) (D.e h'' e z u).hom) ≫
        D.mulL h ((h'.trans h'').trans e) (D.bx h x) (D.e h' (h''.trans e) y _).hom ≫
          (D.e h ((h'.trans h'').trans e) x _).hom =
      D.mulL h ((h'.trans h'').trans e) (D.bx h x)
          (D.mulR (h'.trans h'') e (D.e h' h'' y z).hom (D.bx e u)) ≫
        D.mulL h ((h'.trans h'').trans e) (D.bx h x) (D.e (h'.trans h'') e _ u).hom ≫
          (D.e h ((h'.trans h'').trans e) x _).hom ≫
            (D.box i q _).map (((pairComp A B h ((h'.trans h'').trans e)).obj x).map
              (pairAssoc A B h' h'' e y z u).hom) := by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, D.assoc_e,
      Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, D.e_right]
  rw [hl, ← reassoc_of% (D.assoc_middle h (h'.trans h'') e (D.bx h x) (D.e h' h'' y z).hom
      (D.bx e u)), reassoc_of% (D.assoc_e h (h'.trans h'') e x _ u), ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Category.assoc,
    D.assoc_e h h' h'' x y z, Functor.map_comp, Functor.map_comp, NatTrans.comp_app,
    NatTrans.comp_app, Category.assoc, Category.assoc, reassoc_of% (D.e_left _ e)]
  rw [← reassoc_of% (D.assoc_right h h' (h''.trans e)
      (D.bx h x) (D.bx h' y) (D.e h'' e z u).hom), D.assoc_e h h' (h''.trans e) x y,
    ← Category.assoc (D.mulL _ _ (D.mul h h' _ _) (D.e h'' e z u).hom), D.exchange,
    Category.assoc, ← reassoc_of% (D.assoc_left (h.trans h') h'' e (D.e h h' x y).hom
      (D.bx h'' z) (D.bx e u)), reassoc_of% (D.assoc_e (h.trans h') h'' e _ z u)]
  simp only [← Functor.map_comp]
  exact congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ (D.box i q _).map t)
    (Prod.ext (A.pentagon h h' h'' e x.1 y.1 z.1 u.1) (B.pentagon h h' h'' e x.2 y.2 z.2 u.2))

/-- The pentagon. -/
theorem pentagon (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (e : p ≤ q) (X : (D.hom i j h).Obj)
    (Y : (D.hom j l h').Obj) (Z : (D.hom l p h'').Obj) (W : (D.hom p q e).Obj) :
    D.mulR ((h.trans h').trans h'') e (D.assoc h h' h'' X Y Z).hom W ≫
        (D.assoc h (h'.trans h'') e X (D.mul h' h'' Y Z) W).hom ≫
          D.mulL h ((h'.trans h'').trans e) X (D.assoc h' h'' e Y Z W).hom =
      (D.assoc (h.trans h') h'' e (D.mul h h' X Y) Z W).hom ≫
        (D.assoc h h' (h''.trans e) X Y (D.mul h'' e Z W)).hom := by
  -- the first variable
  refine (D.isBase i j h).app_eq
    (((D.cocontinuous_right h h' Y).comp (D.cocontinuous_right _ h'' Z)).comp
      (D.cocontinuous_right _ e W))
    (D.cocontinuous_right h _ (D.mul h' (h''.trans e) Y (D.mul h'' e Z W)))
    (fun X ↦ D.mulR ((h.trans h').trans h'') e (D.assoc h h' h'' X Y Z).hom W ≫
      (D.assoc h (h'.trans h'') e X (D.mul h' h'' Y Z) W).hom ≫
        D.mulL h ((h'.trans h'').trans e) X (D.assoc h' h'' e Y Z W).hom)
    (fun X ↦ (D.assoc (h.trans h') h'' e (D.mul h h' X Y) Z W).hom ≫
      (D.assoc h h' (h''.trans e) X Y (D.mul h'' e Z W)).hom)
    (fun {X X'} f ↦ ?_) (fun {X X'} f ↦ ?_) (fun x ↦ ?_) X
  · change D.mulR _ e (D.mulR _ h'' (D.mulR h h' f Y) Z) W ≫ _ =
      _ ≫ D.mulR h _ f (D.mul h' (h''.trans e) Y (D.mul h'' e Z W))
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, D.assoc_left, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% (D.assoc_left h (h'.trans h'') e),
      ← NatTrans.naturality]
    simp only [Category.assoc]
  · change D.mulR _ e (D.mulR _ h'' (D.mulR h h' f Y) Z) W ≫ _ =
      _ ≫ D.mulR h _ f (D.mul h' (h''.trans e) Y (D.mul h'' e Z W))
    rw [reassoc_of% (D.assoc_left (h.trans h') h'' e), D.assoc_left, Category.assoc]
  -- the second variable
  refine (D.isBase j l h').app_eq
    (((D.cocontinuous_left h h' (D.bx h x)).comp (D.cocontinuous_right _ h'' Z)).comp
      (D.cocontinuous_right _ e W))
    ((D.cocontinuous_right h' (h''.trans e) (D.mul h'' e Z W)).comp
      (D.cocontinuous_left h _ (D.bx h x)))
    (fun Y ↦ D.mulR ((h.trans h').trans h'') e (D.assoc h h' h'' (D.bx h x) Y Z).hom W ≫
      (D.assoc h (h'.trans h'') e (D.bx h x) (D.mul h' h'' Y Z) W).hom ≫
        D.mulL h ((h'.trans h'').trans e) (D.bx h x) (D.assoc h' h'' e Y Z W).hom)
    (fun Y ↦ (D.assoc (h.trans h') h'' e (D.mul h h' (D.bx h x) Y) Z W).hom ≫
      (D.assoc h h' (h''.trans e) (D.bx h x) Y (D.mul h'' e Z W)).hom)
    (fun {Y Y'} g ↦ ?_) (fun {Y Y'} g ↦ ?_) (fun y ↦ ?_) Y
  · change D.mulR _ e (D.mulR _ h'' (D.mulL h h' _ g) Z) W ≫ _ =
      _ ≫ D.mulL h _ _ (D.mulR h' (h''.trans e) g (D.mul h'' e Z W))
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, D.assoc_middle, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% (D.assoc_middle h (h'.trans h'') e),
      ← Functor.map_comp, D.assoc_left, Functor.map_comp]
    simp only [Category.assoc]
  · change D.mulR _ e (D.mulR _ h'' (D.mulL h h' _ g) Z) W ≫ _ =
      _ ≫ D.mulL h _ _ (D.mulR h' (h''.trans e) g (D.mul h'' e Z W))
    rw [reassoc_of% (D.assoc_left (h.trans h') h'' e), D.assoc_middle, Category.assoc]
  -- the third variable
  refine (D.isBase l p h'').app_eq
    ((D.cocontinuous_left (h.trans h') h'' (D.mul h h' (D.bx h x) (D.bx h' y))).comp
      (D.cocontinuous_right _ e W))
    (((D.cocontinuous_right h'' e W).comp (D.cocontinuous_left h' _ (D.bx h' y))).comp
      (D.cocontinuous_left h _ (D.bx h x)))
    (fun Z ↦ D.mulR ((h.trans h').trans h'') e
        (D.assoc h h' h'' (D.bx h x) (D.bx h' y) Z).hom W ≫
      (D.assoc h (h'.trans h'') e (D.bx h x) (D.mul h' h'' (D.bx h' y) Z) W).hom ≫
        D.mulL h ((h'.trans h'').trans e) (D.bx h x) (D.assoc h' h'' e (D.bx h' y) Z W).hom)
    (fun Z ↦ (D.assoc (h.trans h') h'' e (D.mul h h' (D.bx h x) (D.bx h' y)) Z W).hom ≫
      (D.assoc h h' (h''.trans e) (D.bx h x) (D.bx h' y) (D.mul h'' e Z W)).hom)
    (fun {Z Z'} g ↦ ?_) (fun {Z Z'} g ↦ ?_) (fun z ↦ ?_) Z
  · change D.mulR _ e (D.mulL _ h'' _ g) W ≫ _ =
      _ ≫ D.mulL h _ _ (D.mulL h' _ _ (D.mulR h'' e g W))
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, D.assoc_right, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% (D.assoc_middle h (h'.trans h'') e),
      ← Functor.map_comp, D.assoc_middle, Functor.map_comp]
    simp only [Category.assoc]
  · change D.mulR _ e (D.mulL _ h'' _ g) W ≫ _ =
      _ ≫ D.mulL h _ _ (D.mulL h' _ _ (D.mulR h'' e g W))
    rw [reassoc_of% (D.assoc_middle (h.trans h') h'' e), D.assoc_right, Category.assoc]
  -- the fourth variable
  refine (D.isBase p q e).app_eq
    (D.cocontinuous_left _ e
      (D.mul (h.trans h') h'' (D.mul h h' (D.bx h x) (D.bx h' y)) (D.bx h'' z)))
    (((D.cocontinuous_left h'' e (D.bx h'' z)).comp
      (D.cocontinuous_left h' _ (D.bx h' y))).comp (D.cocontinuous_left h _ (D.bx h x)))
    (fun W ↦ D.mulR ((h.trans h').trans h'') e
        (D.assoc h h' h'' (D.bx h x) (D.bx h' y) (D.bx h'' z)).hom W ≫
      (D.assoc h (h'.trans h'') e (D.bx h x) (D.mul h' h'' (D.bx h' y) (D.bx h'' z)) W).hom ≫
        D.mulL h ((h'.trans h'').trans e) (D.bx h x)
          (D.assoc h' h'' e (D.bx h' y) (D.bx h'' z) W).hom)
    (fun W ↦ (D.assoc (h.trans h') h'' e (D.mul h h' (D.bx h x) (D.bx h' y)) (D.bx h'' z) W).hom ≫
      (D.assoc h h' (h''.trans e) (D.bx h x) (D.bx h' y) (D.mul h'' e (D.bx h'' z) W)).hom)
    (fun {W W'} g ↦ ?_) (fun {W W'} g ↦ ?_) (fun u ↦ D.pentagon_bx h h' h'' e x y z u) W
  · change D.mulL _ e _ g ≫ _ = _ ≫ D.mulL h _ _ (D.mulL h' _ _ (D.mulL h'' e _ g))
    rw [NatTrans.naturality_assoc, reassoc_of% (D.assoc_right h (h'.trans h'') e),
      ← Functor.map_comp, D.assoc_right, Functor.map_comp]
    simp only [Category.assoc]
  · change D.mulL _ e _ g ≫ _ = _ ≫ D.mulL h _ _ (D.mulL h' _ _ (D.mulL h'' e _ g))
    rw [reassoc_of% (D.assoc_right (h.trans h') h'' e), D.assoc_right, Category.assoc]

/-- The triangle. -/
theorem triangle (h : i ≤ j) (h' : j ≤ l) (X : (D.hom i j h).Obj) (Y : (D.hom j l h').Obj) :
    (D.assoc h le_rfl h' X (D.unit j) Y).hom ≫ D.mulL h h' X ((D.leftUnitor h').hom.app Y) =
      D.mulR h h' ((D.rightUnitor h).hom.app X) Y := by
  refine (D.isBase i j h).app_eq
    ((D.cocontinuous_right h le_rfl (D.unit j)).comp (D.cocontinuous_right _ h' Y))
    (D.cocontinuous_right h h' Y)
    (fun X ↦ (D.assoc h le_rfl h' X (D.unit j) Y).hom ≫
      D.mulL h h' X ((D.leftUnitor h').hom.app Y))
    (fun X ↦ D.mulR h h' ((D.rightUnitor h).hom.app X) Y)
    (fun {X X'} f ↦ ?_) (fun {X X'} f ↦ ?_) (fun x ↦ ?_) X
  · change D.mulR _ h' (D.mulR h le_rfl f (D.unit j)) Y ≫ _ = _ ≫ D.mulR h h' f Y
    rw [reassoc_of% (D.assoc_left h le_rfl h'), Category.assoc]
    exact congrArg (_ ≫ ·) (((D.comp h h').map f).naturality _).symm
  · change D.mulR _ h' (D.mulR h le_rfl f (D.unit j)) Y ≫ _ = _ ≫ D.mulR h h' f Y
    rw [← NatTrans.comp_app, ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp]
    exact congrArg (fun t ↦ ((D.comp h h').map t).app Y) ((D.rightUnitor h).hom.naturality f)
  refine (D.isBase j l h').app_eq
    (D.cocontinuous_left _ h' (D.mul h le_rfl (D.bx h x) (D.unit j)))
    (D.cocontinuous_left h h' (D.bx h x))
    (fun Y ↦ (D.assoc h le_rfl h' (D.bx h x) (D.unit j) Y).hom ≫
      D.mulL h h' (D.bx h x) ((D.leftUnitor h').hom.app Y))
    (fun Y ↦ D.mulR h h' ((D.rightUnitor h).hom.app (D.bx h x)) Y)
    (fun {Y Y'} g ↦ ?_) (fun {Y Y'} g ↦ NatTrans.naturality _ g) (fun y ↦ ?_) Y
  · change D.mulL _ h' _ g ≫ _ = _ ≫ D.mulL h h' _ g
    rw [reassoc_of% (D.assoc_right h le_rfl h'), ← Functor.map_comp, Category.assoc,
      ← Functor.map_comp]
    exact congrArg (fun t ↦ _ ≫ D.mulL h h' (D.bx h x) t) ((D.leftUnitor h').hom.naturality g)
  have key : (D.assoc h le_rfl h' (D.bx h x) (D.unit j) (D.bx h' y)).hom ≫
      D.mulL h h' (D.bx h x) ((D.e le_rfl h' (A.unit j, B.unit j) y).hom ≫
          (D.box j l h').map (pairLu A B h' y).hom) ≫ (D.e h h' x y).hom =
    D.mulR h h' ((D.e h le_rfl x (A.unit j, B.unit j)).hom ≫
        (D.box i j h).map (pairRu A B h x).hom) (D.bx h' y) ≫ (D.e h h' x y).hom := by
    simp only [mulL, mulR, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [D.e_right, D.e_left, reassoc_of% (D.assoc_e h le_rfl h' x _ y), ← Functor.map_comp]
    exact congrArg (fun t ↦ _ ≫ _ ≫ (D.box i l _).map t)
      (Prod.ext (A.triangle h h' x.1 y.1) (B.triangle h h' x.2 y.2))
  rw [← cancel_mono (D.e h h' x y).hom, Category.assoc, leftUnitor_bx, rightUnitor_bx]
  exact key

/-- The collage of products of cells. -/
def collage : Collage k P where
  hom := D.hom
  comp := D.comp
  cocontinuous_left := D.cocontinuous_left
  cocontinuous_right := D.cocontinuous_right
  unit := D.unit
  assoc := D.assoc
  assoc_naturality_left h h' h'' _ _ f Y Z := D.assoc_left h h' h'' f Y Z
  assoc_naturality_middle h h' h'' X _ _ g Z := D.assoc_middle h h' h'' X g Z
  assoc_naturality_right h h' h'' X Y _ _ e := D.assoc_right h h' h'' X Y e
  leftUnitor := D.leftUnitor
  rightUnitor := D.rightUnitor
  pentagon := D.pentagon
  triangle := D.triangle

/-- Evaluation of the pairs at two morphisms. -/
theorem bimap_box (h : i ≤ j) {x x' : A.Cell i j h} (f : x ⟶ x') {y y' : B.Cell i j h}
    (g : y ⟶ y') :
    bimap (Functor.curry.obj (D.box i j h)) f g =
      (D.box i j h).map ((f, g) : (x, y) ⟶ (x', y')) := by
  simp only [bimap, Functor.curry_obj_map_app, Functor.curry_obj_obj_map]
  rw [← Functor.map_comp]
  exact congrArg _ (Prod.ext (Category.comp_id f) (Category.id_comp g))

/-- The comparison of composites of pairs is natural in both pairs. -/
theorem e_naturality (h : i ≤ j) (h' : j ≤ l) {x x' : Pair A B i j h} (f : x ⟶ x')
    {y y' : Pair A B j l h'} (g : y ⟶ y') :
    (D.mulR h h' ((D.box i j h).map f) _ ≫ D.mulL h h' _ ((D.box j l h').map g)) ≫
        (D.e h h' x' y').hom = (D.e h h' x y).hom ≫ (D.box i l (h.trans h')).map
          (((pairComp A B h h').map f).app y ≫ ((pairComp A B h h').obj x').map g) := by
  rw [Category.assoc, D.e_right, reassoc_of% (D.e_left h h'), ← Functor.map_comp]

/-- The pairs as a product of collages. -/
def product : CollageProduct A B D.collage where
  functor i j h := Functor.curry.obj (D.box i j h)
  cocontinuous_left i j h :=
      (D.isDeligneProduct i j h).isCocontinuousBilinear.cocontinuousLinear_left
  cocontinuous_right i j h :=
    (D.isDeligneProduct i j h).isCocontinuousBilinear.cocontinuousLinear_right
  interchange h h' X Y X' Y' := D.e h h' (X, Y) (X', Y')
  unitIso _ := Iso.refl _
  interchange_naturality {i j l} h h' {X₁ X₂} f {Y₁ Y₂} g {X₁' X₂'} f' {Y₁' Y₂'} g' := by
    erw [bimap_box, bimap_box, bimap_box]
    exact D.e_naturality h h' (x := (X₁, Y₁)) (x' := (X₂, Y₂)) (f, g) (y := (X₁', Y₁'))
      (y' := (X₂', Y₂')) (f', g')
  interchange_assoc {i j l p} h h' h'' X Y X' Y' X'' Y'' := by
    erw [bimap_box]
    exact (D.assoc_e h h' h'' (X, Y) (X', Y') (X'', Y'')).symm
  interchange_lu {i j} h X Y := by
    erw [bimap_box]
    change D.mulR le_rfl h (𝟙 _) _ ≫ _ ≫ _ = (D.leftUnitor h).hom.app (D.bx h (X, Y))
    rw [leftUnitor_bx, mulR, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl
  interchange_ru {i j} h X Y := by
    erw [bimap_box]
    change D.mulL h le_rfl _ (𝟙 _) ≫ _ ≫ _ = (D.rightUnitor h).hom.app (D.bx h (X, Y))
    rw [rightUnitor_bx, mulL, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

end CollageBases

end BraidedDualizability.TensModel

end
