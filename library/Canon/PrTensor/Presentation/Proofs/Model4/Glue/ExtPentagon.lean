import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ExtBasic

/-!
# The pentagon along the second direction on composite boxes

Rows with products and associators that commute with composition along the first direction are
given, as before the assembly of a plane. If the pentagon holds on two boxes next to each other
and composition of the four rows through their common side is universal, it holds on the composite
box. So in a glued plane it has only to be known on the old points and on the two last points.

## Main results

* `BraidedDualizability.BrTensModel.pentagon_of_parts`: the pentagon on a composite box.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]
  {R : ∀ p q : Q, p ≤ q → Collage k P}
  (V : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r),
    CollageProduct (R p q g) (R q r g') (R p r (g.trans g')))
  (α : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P} (h : i ≤ j)
    (X : (R p q g).Cell i j h) (Y : (R q r g').Cell i j h) (Z : (R r s g'').Cell i j h),
    (V (g.trans g') g'').obj h ((V g g').obj h X Y) Z ≅
      (V g (g'.trans g'')).obj h X ((V g' g'').obj h Y Z))
  (nat : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P} (h : i ≤ j)
    {X X' : (R p q g).Cell i j h} (f : X ⟶ X') {Y Y' : (R q r g').Cell i j h} (f' : Y ⟶ Y')
    {Z Z' : (R r s g'').Cell i j h} (f'' : Z ⟶ Z'),
    (V (g.trans g') g'').map h ((V g g').map h f f') f'' ≫ (α g g' g'' h X' Y' Z').hom =
      (α g g' g'' h X Y Z).hom ≫ (V g (g'.trans g'')).map h f ((V g' g'').map h f' f''))
  (comp : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j l : P}
    (h : i ≤ j) (h' : j ≤ l) (X : (R p q g).Cell i j h) (Y : (R q r g').Cell i j h)
    (Z : (R r s g'').Cell i j h) (X' : (R p q g).Cell j l h')
    (Y' : (R q r g').Cell j l h') (Z' : (R r s g'').Cell j l h'),
    ((V (g.trans g') g'').interchange h h' ((V g g').obj h X Y) Z
          ((V g g').obj h' X' Y') Z').hom ≫
        (V (g.trans g') g'').map (h.trans h')
            ((V g g').interchange h h' X Y X' Y').hom (𝟙 _) ≫
          (α g g' g'' (h.trans h') ((R p q g).mul h h' X X')
            ((R q r g').mul h h' Y Y') ((R r s g'').mul h h' Z Z')).hom =
      (R p s ((g.trans g').trans g'')).mulHom h h' (α g g' g'' h X Y Z).hom
          (α g g' g'' h' X' Y' Z').hom ≫
        ((V g (g'.trans g'')).interchange h h' X ((V g' g'').obj h Y Z) X'
          ((V g' g'').obj h' Y' Z')).hom ≫
          (V g (g'.trans g'')).map (h.trans h') (𝟙 _)
            ((V g' g'').interchange h h' Y Z Y' Z').hom)
  {p q r s t : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) (e : s ≤ t)

/-- One way round the pentagon, by three associators. -/
def pentagonLong {i j : P} (h : i ≤ j) (X : (R p q g).Cell i j h) (Y : (R q r g').Cell i j h)
    (Z : (R r s g'').Cell i j h) (W : (R s t e).Cell i j h) :
    (V ((g.trans g').trans g'') e).obj h ((V (g.trans g') g'').obj h ((V g g').obj h X Y) Z) W ⟶
      (V g ((g'.trans g'').trans e)).obj h X
        ((V g' (g''.trans e)).obj h Y ((V g'' e).obj h Z W)) :=
  (V ((g.trans g').trans g'') e).map h (α g g' g'' h X Y Z).hom (𝟙 W) ≫
    (α g (g'.trans g'') e h X ((V g' g'').obj h Y Z) W).hom ≫
      (V g ((g'.trans g'').trans e)).map h (𝟙 X) (α g' g'' e h Y Z W).hom

/-- The other way round, by two associators. -/
def pentagonShort {i j : P} (h : i ≤ j) (X : (R p q g).Cell i j h) (Y : (R q r g').Cell i j h)
    (Z : (R r s g'').Cell i j h) (W : (R s t e).Cell i j h) :
    (V ((g.trans g').trans g'') e).obj h ((V (g.trans g') g'').obj h ((V g g').obj h X Y) Z) W ⟶
      (V g ((g'.trans g'').trans e)).obj h X
        ((V g' (g''.trans e)).obj h Y ((V g'' e).obj h Z W)) :=
  (α (g.trans g') g'' e h ((V g g').obj h X Y) Z W).hom ≫
    (α g g' (g''.trans e) h X Y ((V g'' e).obj h Z W)).hom

/-- The exchange of four factors nested to the left with composition. -/
def leftExchange {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (R p q g).Cell i j h)
    (Y : (R q r g').Cell i j h) (Z : (R r s g'').Cell i j h) (W : (R s t e).Cell i j h)
    (X' : (R p q g).Cell j l h') (Y' : (R q r g').Cell j l h') (Z' : (R r s g'').Cell j l h')
    (W' : (R s t e).Cell j l h') :
    (R p t (((g.trans g').trans g'').trans e)).mul h h'
        ((V _ e).obj h ((V _ g'').obj h ((V g g').obj h X Y) Z) W)
        ((V _ e).obj h' ((V _ g'').obj h' ((V g g').obj h' X' Y') Z') W') ≅
      (V _ e).obj (h.trans h') ((V _ g'').obj (h.trans h') ((V g g').obj (h.trans h')
        ((R p q g).mul h h' X X') ((R q r g').mul h h' Y Y')) ((R r s g'').mul h h' Z Z'))
        ((R s t e).mul h h' W W') :=
  (V _ e).interchange h h' _ W _ W' ≪≫
    (V _ e).mapIso (h.trans h') ((V _ g'').interchange h h' _ Z _ Z') (Iso.refl _) ≪≫
      (V _ e).mapIso (h.trans h')
        ((V _ g'').mapIso (h.trans h') ((V g g').interchange h h' X Y X' Y') (Iso.refl _))
        (Iso.refl _)

/-- The exchange of four factors nested to the right with composition. -/
def rightExchange {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (R p q g).Cell i j h)
    (Y : (R q r g').Cell i j h) (Z : (R r s g'').Cell i j h) (W : (R s t e).Cell i j h)
    (X' : (R p q g).Cell j l h') (Y' : (R q r g').Cell j l h') (Z' : (R r s g'').Cell j l h')
    (W' : (R s t e).Cell j l h') :
    (R p t (((g.trans g').trans g'').trans e)).mul h h'
        ((V g _).obj h X ((V g' _).obj h Y ((V g'' e).obj h Z W)))
        ((V g _).obj h' X' ((V g' _).obj h' Y' ((V g'' e).obj h' Z' W'))) ≅
      (V g ((g'.trans g'').trans e)).obj (h.trans h') ((R p q g).mul h h' X X')
        ((V g' (g''.trans e)).obj (h.trans h') ((R q r g').mul h h' Y Y')
          ((V g'' e).obj (h.trans h') ((R r s g'').mul h h' Z Z') ((R s t e).mul h h' W W'))) :=
  (V g ((g'.trans g'').trans e)).interchange h h' X _ X' _ ≪≫
    (V g ((g'.trans g'').trans e)).mapIso (h.trans h') (Iso.refl _)
        ((V g' (g''.trans e)).interchange h h' Y _ Y' _) ≪≫
      (V g ((g'.trans g'').trans e)).mapIso (h.trans h') (Iso.refl _)
        ((V g' (g''.trans e)).mapIso (h.trans h') (Iso.refl _)
          ((V g'' e).interchange h h' Z W Z' W'))

include nat comp

/-- The short side of the pentagon commutes with composition of boxes. -/
theorem pentagonShort_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (R p q g).Cell i j h)
    (Y : (R q r g').Cell i j h) (Z : (R r s g'').Cell i j h) (W : (R s t e).Cell i j h)
    (X' : (R p q g).Cell j l h') (Y' : (R q r g').Cell j l h') (Z' : (R r s g'').Cell j l h')
    (W' : (R s t e).Cell j l h') :
    (leftExchange V g g' g'' e h h' X Y Z W X' Y' Z' W').hom ≫
        pentagonShort V α g g' g'' e (h.trans h') ((R p q g).mul h h' X X')
          ((R q r g').mul h h' Y Y') ((R r s g'').mul h h' Z Z') ((R s t e).mul h h' W W') =
      (R p t (((g.trans g').trans g'').trans e)).mulHom h h'
          (pentagonShort V α g g' g'' e h X Y Z W) (pentagonShort V α g g' g'' e h' X' Y' Z' W') ≫
        (rightExchange V g g' g'' e h h' X Y Z W X' Y' Z' W').hom := by
  simp only [pentagonShort, leftExchange, rightExchange, Iso.trans_hom,
    CollageProduct.mapIso_hom, Iso.refl_hom, Category.assoc]
  have n := nat (g.trans g') g'' e (h.trans h') ((V g g').interchange h h' X Y X' Y').hom
    (𝟙 ((R r s g'').mul h h' Z Z')) (𝟙 ((R s t e).mul h h' W W'))
  rw [reassoc_of% n]
  have c := comp (g.trans g') g'' e h h' ((V g g').obj h X Y) Z W ((V g g').obj h' X' Y') Z' W'
  rw [reassoc_of% c]
  have c' := comp g g' (g''.trans e) h h' X Y ((V g'' e).obj h Z W) X' Y'
    ((V g'' e).obj h' Z' W')
  rw [CollageProduct.map_id, CollageProduct.map_comp_assoc, Category.id_comp, Category.comp_id,
    ← Category.comp_id ((V g g').interchange h h' X Y X' Y').hom,
    ← Category.id_comp ((V g'' e).interchange h h' Z W Z' W').hom,
    ← CollageProduct.map_comp_assoc]
  have n' := nat g g' (g''.trans e) (h.trans h') (𝟙 ((R p q g).mul h h' X X'))
    (𝟙 ((R q r g').mul h h' Y Y')) ((V g'' e).interchange h h' Z W Z' W').hom
  rw [CollageProduct.map_id] at n'
  rw [n', reassoc_of% c', Collage.mulHom_comp_assoc, Category.id_comp]

/-- The long side of the pentagon commutes with composition of boxes. -/
theorem pentagonLong_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (R p q g).Cell i j h)
    (Y : (R q r g').Cell i j h) (Z : (R r s g'').Cell i j h) (W : (R s t e).Cell i j h)
    (X' : (R p q g).Cell j l h') (Y' : (R q r g').Cell j l h') (Z' : (R r s g'').Cell j l h')
    (W' : (R s t e).Cell j l h') :
    (leftExchange V g g' g'' e h h' X Y Z W X' Y' Z' W').hom ≫
        pentagonLong V α g g' g'' e (h.trans h') ((R p q g).mul h h' X X')
          ((R q r g').mul h h' Y Y') ((R r s g'').mul h h' Z Z') ((R s t e).mul h h' W W') =
      (R p t (((g.trans g').trans g'').trans e)).mulHom h h'
          (pentagonLong V α g g' g'' e h X Y Z W) (pentagonLong V α g g' g'' e h' X' Y' Z' W') ≫
        (rightExchange V g g' g'' e h h' X Y Z W X' Y' Z' W').hom := by
  simp only [pentagonLong, leftExchange, rightExchange, Iso.trans_hom,
    CollageProduct.mapIso_hom, Iso.refl_hom, Category.assoc]
  have c₁ := comp g g' g'' h h' X Y Z X' Y' Z'
  rw [CollageProduct.map_comp_assoc, CollageProduct.map_comp_assoc, Category.id_comp,
    Category.id_comp, Category.assoc, c₁,
    ← Category.id_comp (𝟙 ((R s t e).mul h h' W W')), ← CollageProduct.map_comp_assoc,
    ← Collage.mulHom_id (R s t e) h h' W W',
    ← reassoc_of% (V ((g.trans g').trans g'') e).interchange_naturality h h']
  have n := nat g (g'.trans g'') e (h.trans h') (𝟙 ((R p q g).mul h h' X X'))
    ((V g' g'').interchange h h' Y Z Y' Z').hom (𝟙 ((R s t e).mul h h' W W'))
  rw [Collage.mulHom_id, ← Category.id_comp (𝟙 ((R s t e).mul h h' W W')),
    ← CollageProduct.map_comp_assoc, reassoc_of% n]
  have c₂ := comp g (g'.trans g'') e h h' X ((V g' g'').obj h Y Z) W X'
    ((V g' g'').obj h' Y' Z') W'
  rw [reassoc_of% c₂, CollageProduct.map_comp, CollageProduct.map_comp,
    Category.id_comp, Category.id_comp]
  have c₃ := comp g' g'' e h h' Y Z W Y' Z' W'
  rw [c₃, ← Category.id_comp (𝟙 ((R p q g).mul h h' X X')), ← CollageProduct.map_comp,
    ← Collage.mulHom_id (R p q g) h h' X X',
    ← reassoc_of% (V g ((g'.trans g'').trans e)).interchange_naturality h h',
    Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, Category.assoc, Category.assoc,
    Collage.mulHom_id, CollageProduct.map_comp]
  simp only [Category.id_comp]

omit comp in
/-- The short side of the pentagon is natural. -/
theorem pentagonShort_naturality {i j : P} (h : i ≤ j) {X X' : (R p q g).Cell i j h}
    (a : X ⟶ X') {Y Y' : (R q r g').Cell i j h} (b : Y ⟶ Y') {Z Z' : (R r s g'').Cell i j h}
    (c : Z ⟶ Z') {W W' : (R s t e).Cell i j h} (d : W ⟶ W') :
    (V _ e).map h ((V _ g'').map h ((V g g').map h a b) c) d ≫
        pentagonShort V α g g' g'' e h X' Y' Z' W' =
      pentagonShort V α g g' g'' e h X Y Z W ≫
        (V g ((g'.trans g'').trans e)).map h a
          ((V g' (g''.trans e)).map h b ((V g'' e).map h c d)) := by
  simp only [pentagonShort, Category.assoc]
  rw [reassoc_of% nat (g.trans g') g'' e h ((V g g').map h a b) c d,
    nat g g' (g''.trans e) h a b ((V g'' e).map h c d)]

omit comp in
/-- The long side of the pentagon is natural. -/
theorem pentagonLong_naturality {i j : P} (h : i ≤ j) {X X' : (R p q g).Cell i j h}
    (a : X ⟶ X') {Y Y' : (R q r g').Cell i j h} (b : Y ⟶ Y') {Z Z' : (R r s g'').Cell i j h}
    (c : Z ⟶ Z') {W W' : (R s t e).Cell i j h} (d : W ⟶ W') :
    (V _ e).map h ((V _ g'').map h ((V g g').map h a b) c) d ≫
        pentagonLong V α g g' g'' e h X' Y' Z' W' =
      pentagonLong V α g g' g'' e h X Y Z W ≫
        (V g ((g'.trans g'').trans e)).map h a
          ((V g' (g''.trans e)).map h b ((V g'' e).map h c d)) := by
  simp only [pentagonLong, Category.assoc]
  rw [CollageProduct.map_comp_assoc, nat g g' g'' h a b c, Category.comp_id,
    ← Category.id_comp d, ← CollageProduct.map_comp_assoc,
    reassoc_of% nat g (g'.trans g'') e h a ((V g' g'').map h b c) d,
    CollageProduct.map_comp, Category.comp_id, nat g' g'' e h b c d, Category.id_comp]
  rw [CollageProduct.map_comp, Category.id_comp]

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

omit nat comp in
/-- The equation between the two ways round, in the form in which a plane states the pentagon. -/
theorem pentagonLong_eq_short_iff {i j : P} (h : i ≤ j) (X : (R p q g).Cell i j h)
    (Y : (R q r g').Cell i j h) (Z : (R r s g'').Cell i j h) (W : (R s t e).Cell i j h) :
    pentagonLong V α g g' g'' e h X Y Z W = pentagonShort V α g g' g'' e h X Y Z W ↔
      (((V ((g.trans g').trans g'') e).functor i j h).map (α g g' g'' h X Y Z).hom).app W ≫
          (α g (g'.trans g'') e h X ((V g' g'').obj h Y Z) W).hom ≫
            (((V g ((g'.trans g'').trans e)).functor i j h).obj X).map
              (α g' g'' e h Y Z W).hom =
        (α (g.trans g') g'' e h ((V g g').obj h X Y) Z W).hom ≫
          (α g g' (g''.trans e) h X Y ((V g'' e).obj h Z W)).hom := by
  simp [pentagonLong, pentagonShort, bimap]

/-- If the pentagon holds on two boxes next to each other, it holds on the composite box. -/
theorem pentagon_of_parts {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (u₁ : ((R p q g).balanced h h').IsBalancedDeligneKellyProduct)
    (u₂ : ((R q r g').balanced h h').IsBalancedDeligneKellyProduct)
    (u₃ : ((R r s g'').balanced h h').IsBalancedDeligneKellyProduct)
    (u₄ : ((R s t e).balanced h h').IsBalancedDeligneKellyProduct)
    (e₁ : ∀ X Y Z W, pentagonLong V α g g' g'' e h X Y Z W =
      pentagonShort V α g g' g'' e h X Y Z W)
    (e₂ : ∀ X Y Z W, pentagonLong V α g g' g'' e h' X Y Z W =
      pentagonShort V α g g' g'' e h' X Y Z W)
    (X : (R p q g).Cell i l (h.trans h')) (Y : (R q r g').Cell i l (h.trans h'))
    (Z : (R r s g'').Cell i l (h.trans h')) (W : (R s t e).Cell i l (h.trans h')) :
    pentagonLong V α g g' g'' e (h.trans h') X Y Z W =
      pentagonShort V α g g' g'' e (h.trans h') X Y Z W := by
  refine app_eq_of_mul u₁
    ((((V g g').cocontinuous_right i l _ Y).comp
      ((V (g.trans g') g'').cocontinuous_right i l _ Z)).comp
      ((V ((g.trans g').trans g'') e).cocontinuous_right i l _ W))
    ((V g ((g'.trans g'').trans e)).cocontinuous_right i l _
      ((V g' (g''.trans e)).obj (h.trans h') Y ((V g'' e).obj (h.trans h') Z W)))
    (fun X ↦ pentagonLong V α g g' g'' e (h.trans h') X Y Z W)
    (fun X ↦ pentagonShort V α g g' g'' e (h.trans h') X Y Z W)
    (fun w ↦ ?_) (fun w ↦ ?_) (fun a a' ↦ ?_) X
  · simpa [bimap] using pentagonLong_naturality V α nat g g' g'' e (h.trans h') w (𝟙 Y) (𝟙 Z) (𝟙 W)
  · simpa [bimap] using
      pentagonShort_naturality V α nat g g' g'' e (h.trans h') w (𝟙 Y) (𝟙 Z) (𝟙 W)
  refine app_eq_of_mul u₂
    ((((V g g').cocontinuous_left i l _ ((R p q g).mul h h' a a')).comp
        ((V (g.trans g') g'').cocontinuous_right i l _ Z)).comp
      ((V ((g.trans g').trans g'') e).cocontinuous_right i l _ W))
    (((V g' (g''.trans e)).cocontinuous_right i l _ ((V g'' e).obj (h.trans h') Z W)).comp
      ((V g ((g'.trans g'').trans e)).cocontinuous_left i l _ ((R p q g).mul h h' a a')))
    (fun Y ↦ pentagonLong V α g g' g'' e (h.trans h') _ Y Z W)
    (fun Y ↦ pentagonShort V α g g' g'' e (h.trans h') _ Y Z W)
    (fun w ↦ ?_) (fun w ↦ ?_) (fun b b' ↦ ?_) Y
  · simpa [bimap] using pentagonLong_naturality V α nat g g' g'' e (h.trans h')
      (𝟙 ((R p q g).mul h h' a a')) w (𝟙 Z) (𝟙 W)
  · simpa [bimap] using pentagonShort_naturality V α nat g g' g'' e (h.trans h')
      (𝟙 ((R p q g).mul h h' a a')) w (𝟙 Z) (𝟙 W)
  refine app_eq_of_mul u₃
    (((V (g.trans g') g'').cocontinuous_left i l _
        ((V g g').obj (h.trans h') ((R p q g).mul h h' a a') ((R q r g').mul h h' b b'))).comp
      ((V ((g.trans g').trans g'') e).cocontinuous_right i l _ W))
    ((((V g'' e).cocontinuous_right i l _ W).comp
        ((V g' (g''.trans e)).cocontinuous_left i l _ ((R q r g').mul h h' b b'))).comp
      ((V g ((g'.trans g'').trans e)).cocontinuous_left i l _ ((R p q g).mul h h' a a')))
    (fun Z ↦ pentagonLong V α g g' g'' e (h.trans h') _ _ Z W)
    (fun Z ↦ pentagonShort V α g g' g'' e (h.trans h') _ _ Z W)
    (fun w ↦ ?_) (fun w ↦ ?_) (fun c c' ↦ ?_) Z
  · simpa [bimap] using pentagonLong_naturality V α nat g g' g'' e (h.trans h')
      (𝟙 ((R p q g).mul h h' a a')) (𝟙 ((R q r g').mul h h' b b')) w (𝟙 W)
  · simpa [bimap] using pentagonShort_naturality V α nat g g' g'' e (h.trans h')
      (𝟙 ((R p q g).mul h h' a a')) (𝟙 ((R q r g').mul h h' b b')) w (𝟙 W)
  refine app_eq_of_mul u₄
    ((V ((g.trans g').trans g'') e).cocontinuous_left i l _
      ((V (g.trans g') g'').obj (h.trans h')
        ((V g g').obj (h.trans h') ((R p q g).mul h h' a a') ((R q r g').mul h h' b b'))
        ((R r s g'').mul h h' c c')))
    ((((V g'' e).cocontinuous_left i l _ ((R r s g'').mul h h' c c')).comp
        ((V g' (g''.trans e)).cocontinuous_left i l _ ((R q r g').mul h h' b b'))).comp
      ((V g ((g'.trans g'').trans e)).cocontinuous_left i l _ ((R p q g).mul h h' a a')))
    (fun W ↦ pentagonLong V α g g' g'' e (h.trans h') _ _ _ W)
    (fun W ↦ pentagonShort V α g g' g'' e (h.trans h') _ _ _ W)
    (fun w ↦ ?_) (fun w ↦ ?_) (fun d d' ↦ ?_) W
  · simpa [bimap] using pentagonLong_naturality V α nat g g' g'' e (h.trans h')
      (𝟙 ((R p q g).mul h h' a a')) (𝟙 ((R q r g').mul h h' b b'))
      (𝟙 ((R r s g'').mul h h' c c')) w
  · simpa [bimap] using pentagonShort_naturality V α nat g g' g'' e (h.trans h')
      (𝟙 ((R p q g).mul h h' a a')) (𝟙 ((R q r g').mul h h' b b'))
      (𝟙 ((R r s g'').mul h h' c c')) w
  rw [← cancel_epi (leftExchange V g g' g'' e h h' a b c d a' b' c' d').hom,
    pentagonLong_comp V α nat comp, pentagonShort_comp V α nat comp, e₁, e₂]

end BraidedDualizability.BrTensModel

end
