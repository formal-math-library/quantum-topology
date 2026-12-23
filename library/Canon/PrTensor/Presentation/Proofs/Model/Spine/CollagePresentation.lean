import Canon.PrTensor.Presentation.Proofs.Model.CollageBundled
import Canon.PrTensor.Presentation.Proofs.Model.Spine.Presentation

/-!
# Composition in a collage on pairs through a point

Fixing one factor of a composition gives a cocontinuous functor between targets of compositions
through a point `p`. These functors, their associators and unitors are given here by what they do
on the pairs that meet at `p`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.Collage

open Canon

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] (B : Collage k P)

attribute [local instance] monoidal leftAction rightAction

open PairPresentation

variable {i j l p q r s : P}

/-- Left composition with a fixed cell, given on pairs meeting at `p`. -/
def leftPresentation (h : i ≤ j) (h' : j ≤ p) (h'' : p ≤ q) (X : B.Cell i j h) :
    PairPresentation (B.balanced h' h'') (B.balanced (h.trans h') h'') where
  functor := (B.comp h (h'.trans h'')).obj X
  cocontinuous := B.cocontinuous_left h (h'.trans h'') X
  fst := (B.comp h h').obj X
  snd := 𝟭 _
  scalar c := c
  fstIso W c := (B.assoc h h' le_rfl X W c).symm
  sndIso _ _ := Iso.refl _
  iso W n := (B.assoc h h' h'' X W n).symm
  iso_naturality_left g n := by
    refine (Iso.comp_inv_eq _).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (Iso.eq_inv_comp _).mpr (B.assoc_naturality_middle h h' h'' X g n).symm
  iso_naturality_right W _ _ e := by
    refine (Iso.comp_inv_eq _).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (Iso.eq_inv_comp _).mpr (B.assoc_naturality_right h h' h'' X W e).symm
  iso_balance W c n := by
    change B.mulLeft h (h'.trans h'') X (B.assoc h' le_rfl h'' W c n).hom ≫
        (B.assoc h h' h'' X W (B.mul le_rfl h'' c n)).inv =
      (B.assoc h (h'.trans le_rfl) h'' X (B.mul h' le_rfl W c) n).inv ≫
        B.mulRight (h.trans h') h'' (B.assoc h h' le_rfl X W c).inv n ≫
          (B.assoc (h.trans h') le_rfl h'' (B.mul h h' X W) c n).hom ≫
            B.mulLeft (h.trans h') h'' (B.mul h h' X W) (𝟙 _)
    rw [mulLeft, mulLeft, CategoryTheory.Functor.map_id, Category.comp_id, Iso.eq_inv_comp,
      ← Category.assoc, Iso.comp_inv_eq, Category.assoc, ← B.pentagon h h' le_rfl h'' X W c n,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp]

/-- Right composition with a fixed cell, given on pairs meeting at `p`. -/
def rightPresentation (h : i ≤ p) (h' : p ≤ q) (h'' : q ≤ r) (t : B.Cell q r h'') :
    PairPresentation (B.balanced h h') (B.balanced h (h'.trans h'')) where
  functor := (B.comp (h.trans h') h'').flip.obj t
  cocontinuous := B.cocontinuous_right (h.trans h') h'' t
  fst := 𝟭 _
  snd := (B.comp h' h'').flip.obj t
  scalar c := c
  fstIso _ _ := Iso.refl _
  sndIso c n := (B.assoc le_rfl h' h'' c n t).symm
  iso W n := B.assoc h h' h'' W n t
  iso_naturality_left g n := B.assoc_naturality_left h h' h'' g n t
  iso_naturality_right W _ _ e := B.assoc_naturality_middle h h' h'' W e t
  iso_balance W c n := by
    change B.mulRight (h.trans h') h'' (B.assoc h le_rfl h' W c n).hom t ≫
        (B.assoc h (le_rfl.trans h') h'' W (B.mul le_rfl h' c n) t).hom =
      (B.assoc (h.trans le_rfl) h' h'' (B.mul h le_rfl W c) n t).hom ≫
        B.mulRight h (h'.trans h'') (𝟙 (B.mul h le_rfl W c)) (B.mul h' h'' n t) ≫
          (B.assoc h le_rfl (h'.trans h'') W c (B.mul h' h'' n t)).hom ≫
            B.mulLeft h (h'.trans h'') W (B.assoc le_rfl h' h'' c n t).inv
    have p := B.pentagon h le_rfl h' h'' W c n t
    simp only [mulLeft, mulRight, CategoryTheory.Functor.map_id, NatTrans.id_app]
    erw [Category.id_comp, ← reassoc_of% p]
    simp [← Functor.map_comp]

/-- The associator, as a transformation in the last variable. -/
def assocLastIso (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ q) (X : B.Cell i j h) (Y : B.Cell j l h') :
    (B.comp (h.trans h') h'').obj (B.mul h h' X Y) ≅
      (B.comp h' h'').obj Y ⋙ (B.comp h (h'.trans h'')).obj X :=
  NatIso.ofComponents (fun Z ↦ B.assoc h h' h'' X Y Z)
    fun e ↦ B.assoc_naturality_right h h' h'' X Y e

/-- The associator, as a transformation in the middle variable. -/
def assocMiddleIso (h : i ≤ j) (h' : j ≤ q) (h'' : q ≤ r) (X : B.Cell i j h)
    (t : B.Cell q r h'') :
    (B.comp h h').obj X ⋙ (B.comp (h.trans h') h'').flip.obj t ≅
      (B.comp h' h'').flip.obj t ⋙ (B.comp h (h'.trans h'')).obj X :=
  NatIso.ofComponents (fun Z ↦ B.assoc h h' h'' X Z t)
    fun e ↦ B.assoc_naturality_middle h h' h'' X e t

/-- The associator, as a transformation in the first variable. -/
def assocFirstIso (h : i ≤ q) (h' : q ≤ r) (h'' : r ≤ s) (t : B.Cell q r h')
    (t' : B.Cell r s h'') :
    (B.comp h h').flip.obj t ⋙ (B.comp (h.trans h') h'').flip.obj t' ≅
      (B.comp h (h'.trans h'')).flip.obj (B.mul h' h'' t t') :=
  NatIso.ofComponents (fun Z ↦ B.assoc h h' h'' Z t t')
    fun e ↦ B.assoc_naturality_left h h' h'' e t t'

/-- The associator in its last variable is presented by associators at `p`. -/
theorem isPresented_assocLast (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (h''' : p ≤ q)
    (X : B.Cell i j h) (Y : B.Cell j l h') :
    IsPresented (B.leftPresentation (h.trans h') h'' h''' (B.mul h h' X Y))
      ((B.leftPresentation h' h'' h''' Y).comp (B.leftPresentation h (h'.trans h'') h''' X))
      (B.assocLastIso h h' (h''.trans h''') X Y).hom
      (fun W ↦ (B.assoc h h' h'' X Y W).hom) fun _ ↦ 𝟙 _ := fun W n ↦ by
  change (B.assoc h h' (h''.trans h''') X Y (B.mul h'' h''' W n)).hom ≫
      B.mulLeft h (h'.trans (h''.trans h''')) X (B.assoc h' h'' h''' Y W n).inv ≫
        (B.assoc h (h'.trans h'') h''' X (B.mul h' h'' Y W) n).inv =
    (B.assoc (h.trans h') h'' h''' (B.mul h h' X Y) W n).inv ≫
      B.mulRight ((h.trans h').trans h'') h''' (B.assoc h h' h'' X Y W).hom n ≫
        B.mulLeft (h.trans (h'.trans h'')) h''' (B.mul h (h'.trans h'') X (B.mul h' h'' Y W)) (𝟙 n)
  rw [Iso.eq_inv_comp, ← reassoc_of% (B.pentagon h h' h'' h''' X Y W n)]
  simp [mulLeft, mulRight]

/-- The associator in its middle variable is presented by associators at `p`. -/
theorem isPresented_assocMiddle (h : i ≤ j) (h' : j ≤ p) (h'' : p ≤ q) (h''' : q ≤ r)
    (X : B.Cell i j h) (t : B.Cell q r h''') :
    IsPresented
      ((B.leftPresentation h h' h'' X).comp (B.rightPresentation (h.trans h') h'' h''' t))
      ((B.rightPresentation h' h'' h''' t).comp (B.leftPresentation h h' (h''.trans h''') X))
      (B.assocMiddleIso h (h'.trans h'') h''' X t).hom (fun _ ↦ 𝟙 _) fun _ ↦ 𝟙 _ := fun W n ↦ by
  change (B.assoc h (h'.trans h'') h''' X (B.mul h' h'' W n) t).hom ≫
      B.mulLeft h ((h'.trans h'').trans h''') X (B.assoc h' h'' h''' W n t).hom ≫
        (B.assoc h h' (h''.trans h''') X W (B.mul h'' h''' n t)).inv =
    (B.mulRight (h.trans (h'.trans h'')) h''' (B.assoc h h' h'' X W n).inv t ≫
      (B.assoc (h.trans h') h'' h''' (B.mul h h' X W) n t).hom) ≫
        B.mulRight (h.trans h') (h''.trans h''') (𝟙 (B.mul h h' X W)) (B.mul h'' h''' n t) ≫
          B.mulLeft (h.trans h') (h''.trans h''') (B.mul h h' X W) (𝟙 _)
  rw [← Category.assoc, Iso.comp_inv_eq]
  simp only [Category.assoc]
  rw [← cancel_epi (B.mulRight ((h.trans h').trans h'') h''' (B.assoc h h' h'' X W n).hom t),
    B.pentagon h h' h'' h''' X W n t]
  simp [mulLeft, mulRight, ← NatTrans.comp_app_assoc, ← Functor.map_comp]

/-- The associator in its first variable is presented by associators at `p`. -/
theorem isPresented_assocFirst (h : i ≤ p) (h' : p ≤ q) (h'' : q ≤ r) (h''' : r ≤ s)
    (t : B.Cell q r h'') (t' : B.Cell r s h''') :
    IsPresented
      ((B.rightPresentation h h' h'' t).comp (B.rightPresentation h (h'.trans h'') h''' t'))
      (B.rightPresentation h h' (h''.trans h''') (B.mul h'' h''' t t'))
      (B.assocFirstIso (h.trans h') h'' h''' t t').hom (fun _ ↦ 𝟙 _)
      fun n ↦ (B.assoc h' h'' h''' n t t').hom := fun W n ↦ by
  change (B.assoc (h.trans h') h'' h''' (B.mul h h' W n) t t').hom ≫
      (B.assoc h h' (h''.trans h''') W n (B.mul h'' h''' t t')).hom =
    (B.mulRight ((h.trans h').trans h'') h''' (B.assoc h h' h'' W n t).hom t' ≫
      (B.assoc h (h'.trans h'') h''' W (B.mul h' h'' n t) t').hom) ≫
        B.mulRight h ((h'.trans h'').trans h''') (𝟙 W) (B.mul (h'.trans h'') h'''
            (B.mul h' h'' n t) t') ≫
          B.mulLeft h ((h'.trans h'').trans h''') W (B.assoc h' h'' h''' n t t').hom
  rw [← B.pentagon h h' h'' h''' W n t t']
  simp [mulLeft, mulRight]

/-- The left unitor is presented by left unitors. -/
theorem isPresented_leftUnitor (h : i ≤ p) (h' : p ≤ q) :
    IsPresented (B.leftPresentation le_rfl h h' (B.unit i))
      (PairPresentation.id (B.balanced h h')) (B.leftUnitor (h.trans h')).hom
      (fun W ↦ (B.lu h W).hom) fun _ ↦ 𝟙 _ := fun W n ↦ by
  change (B.lu (h.trans h') (B.mul h h' W n)).hom ≫ 𝟙 _ =
    (B.assoc le_rfl h h' (B.unit i) W n).inv ≫ B.mulRight h h' (B.lu h W).hom n ≫
      B.mulLeft h h' W (𝟙 n)
  rw [Iso.eq_inv_comp, ← B.assoc_lu h h' W n]
  simp [mulLeft]

/-- The right unitor is presented by right unitors. -/
theorem isPresented_rightUnitor (h : i ≤ p) (h' : p ≤ q) :
    IsPresented (B.rightPresentation h h' le_rfl (B.unit q))
      (PairPresentation.id (B.balanced h h')) (B.rightUnitor (h.trans h')).hom
      (fun _ ↦ 𝟙 _) fun n ↦ (B.ru h' n).hom := fun W n ↦ by
  change (B.ru (h.trans h') (B.mul h h' W n)).hom ≫ 𝟙 _ =
    (B.assoc h h' le_rfl W n (B.unit q)).hom ≫ B.mulRight h h' (𝟙 W) _ ≫
      B.mulLeft h h' W (B.ru h' n).hom
  rw [← B.assoc_ru h h' W n]
  simp [mulLeft, mulRight]

/-- Composition with a morphism on the left is presented by it. -/
theorem isPresented_leftMap (h : i ≤ j) (h' : j ≤ p) (h'' : p ≤ q) {X X' : B.Cell i j h}
    (f : X ⟶ X') :
    IsPresented (B.leftPresentation h h' h'' X) (B.leftPresentation h h' h'' X')
      ((B.comp h (h'.trans h'')).map f) (fun W ↦ B.mulRight h h' f W) fun _ ↦ 𝟙 _ :=
    fun W n ↦ by
  change B.mulRight h (h'.trans h'') f (B.mul h' h'' W n) ≫ (B.assoc h h' h'' X' W n).inv =
    (B.assoc h h' h'' X W n).inv ≫ B.mulRight (h.trans h') h'' (B.mulRight h h' f W) n ≫
      B.mulLeft (h.trans h') h'' _ (𝟙 n)
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, mulLeft, CategoryTheory.Functor.map_id,
    Category.comp_id]
  exact (B.assoc_naturality_left h h' h'' f W n).symm

/-- Composition with a morphism on the right is presented by it. -/
theorem isPresented_rightMap (h : i ≤ p) (h' : p ≤ q) (h'' : q ≤ r) {t t' : B.Cell q r h''}
    (e : t ⟶ t') :
    IsPresented (B.rightPresentation h h' h'' t) (B.rightPresentation h h' h'' t')
      ((B.comp (h.trans h') h'').flip.map e) (fun _ ↦ 𝟙 _) fun n ↦ B.mulLeft h' h'' n e :=
    fun W n ↦ by
  change B.mulLeft (h.trans h') h'' (B.mul h h' W n) e ≫ (B.assoc h h' h'' W n t').hom =
    (B.assoc h h' h'' W n t).hom ≫ B.mulRight h (h'.trans h'') (𝟙 W) _ ≫
      B.mulLeft h (h'.trans h'') W (B.mulLeft h' h'' n e)
  rw [B.assoc_naturality_right h h' h'' W n e]
  simp [mulRight]

end BraidedDualizability.TensModel.Collage

end
