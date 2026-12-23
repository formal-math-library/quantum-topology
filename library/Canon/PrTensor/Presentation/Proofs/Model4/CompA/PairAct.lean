import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Composition of products of cells, followed by morphisms of the factors

Composing two values of a product of collages and then applying morphisms to the two composites is
one operation. It is natural, and its associativity holds factor by factor, so comparisons of
actions derived from the exchange are compared in each factor separately.

## Main definitions

* `BraidedDualizability.BrTensModel.actHom`: the exchange followed by morphisms of the factors.

## Main results

* `BraidedDualizability.BrTensModel.actHom_assoc`: associativity, factor by factor.
* `BraidedDualizability.BrTensModel.actHom_lu`, `BraidedDualizability.BrTensModel.actHom_ru`:
  units act trivially.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}
  (Φ : CollageProduct A B C) {i j l p : P}

/-- The composite of two values of a product, carried to a value by morphisms of the two
factors. -/
def actHom (h : i ≤ j) (h' : j ≤ l) {X : A.Cell i j h} {Y : B.Cell i j h} {X' : A.Cell j l h'}
    {Y' : B.Cell j l h'} {U : A.Cell i l (h.trans h')} {V : B.Cell i l (h.trans h')}
    (f : A.mul h h' X X' ⟶ U) (g : B.mul h h' Y Y' ⟶ V) :
    C.mul h h' (Φ.obj h X Y) (Φ.obj h' X' Y') ⟶ Φ.obj (h.trans h') U V :=
  (Φ.interchange h h' X Y X' Y').hom ≫ Φ.map (h.trans h') f g

/-- Morphisms after the operation join those of the factors. -/
@[reassoc]
theorem actHom_map (h : i ≤ j) (h' : j ≤ l) {X : A.Cell i j h} {Y : B.Cell i j h}
    {X' : A.Cell j l h'} {Y' : B.Cell j l h'} {U U' : A.Cell i l (h.trans h')}
    {V V' : B.Cell i l (h.trans h')} (f : A.mul h h' X X' ⟶ U) (g : B.mul h h' Y Y' ⟶ V)
    (f' : U ⟶ U') (g' : V ⟶ V') :
    actHom Φ h h' f g ≫ Φ.map (h.trans h') f' g' = actHom Φ h h' (f ≫ f') (g ≫ g') := by
  simp only [actHom, Category.assoc, Φ.map_comp]

/-- Morphisms before the operation pass into the factors. -/
@[reassoc]
theorem mulHom_actHom (h : i ≤ j) (h' : j ≤ l) {X₁ X : A.Cell i j h} {Y₁ Y : B.Cell i j h}
    {X₁' X' : A.Cell j l h'} {Y₁' Y' : B.Cell j l h'} {U : A.Cell i l (h.trans h')}
    {V : B.Cell i l (h.trans h')} (a : X₁ ⟶ X) (b : Y₁ ⟶ Y) (a' : X₁' ⟶ X') (b' : Y₁' ⟶ Y')
    (f : A.mul h h' X X' ⟶ U) (g : B.mul h h' Y Y' ⟶ V) :
    C.mulHom h h' (Φ.map h a b) (Φ.map h' a' b') ≫ actHom Φ h h' f g =
      actHom Φ h h' (A.mulHom h h' a a' ≫ f) (B.mulHom h h' b b' ≫ g) := by
  simp only [actHom, ← Category.assoc]
  erw [Φ.interchange_naturality h h' a b a' b']
  simp only [Category.assoc, bimap_comp]

/-- The operation determines the outcome by its factors. -/
theorem actHom_congr (h : i ≤ j) (h' : j ≤ l) {X : A.Cell i j h} {Y : B.Cell i j h}
    {X' : A.Cell j l h'} {Y' : B.Cell j l h'} {U : A.Cell i l (h.trans h')}
    {V : B.Cell i l (h.trans h')} {f f' : A.mul h h' X X' ⟶ U} {g g' : B.mul h h' Y Y' ⟶ V}
    (hf : f = f') (hg : g = g') : actHom Φ h h' f g = actHom Φ h h' f' g' := by
  rw [hf, hg]

/-- The operation is invertible when the morphisms of the factors are. -/
theorem isIso_actHom (h : i ≤ j) (h' : j ≤ l) {X : A.Cell i j h} {Y : B.Cell i j h}
    {X' : A.Cell j l h'} {Y' : B.Cell j l h'} {U : A.Cell i l (h.trans h')}
    {V : B.Cell i l (h.trans h')} (f : A.mul h h' X X' ≅ U) (g : B.mul h h' Y Y' ≅ V) :
    IsIso (actHom Φ h h' f.hom g.hom) :=
  (Φ.interchange h h' X Y X' Y' ≪≫ Φ.mapIso (h.trans h') f g).isIso_hom

/-- Associativity holds when it holds in each factor. -/
theorem actHom_assoc (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) {X : A.Cell i j h} {Y : B.Cell i j h}
    {X' : A.Cell j l h'} {Y' : B.Cell j l h'} {X'' : A.Cell l p h''} {Y'' : B.Cell l p h''}
    {U : A.Cell i l (h.trans h')} {V : B.Cell i l (h.trans h')}
    {U' : A.Cell j p (h'.trans h'')} {V' : B.Cell j p (h'.trans h'')}
    {W : A.Cell i p ((h.trans h').trans h'')} {W' : B.Cell i p ((h.trans h').trans h'')}
    (a : A.mul h h' X X' ⟶ U) (b : B.mul h h' Y Y' ⟶ V)
    (c : A.mul (h.trans h') h'' U X'' ⟶ W) (d : B.mul (h.trans h') h'' V Y'' ⟶ W')
    (a' : A.mul h' h'' X' X'' ⟶ U') (b' : B.mul h' h'' Y' Y'' ⟶ V')
    (c' : A.mul h (h'.trans h'') X U' ⟶ W) (d' : B.mul h (h'.trans h'') Y V' ⟶ W')
    (hA : A.mulRight (h.trans h') h'' a X'' ≫ c =
      (A.assoc h h' h'' X X' X'').hom ≫ A.mulLeft h (h'.trans h'') X a' ≫ c')
    (hB : B.mulRight (h.trans h') h'' b Y'' ≫ d =
      (B.assoc h h' h'' Y Y' Y'').hom ≫ B.mulLeft h (h'.trans h'') Y b' ≫ d') :
    C.mulRight (h.trans h') h'' (actHom Φ h h' a b) (Φ.obj h'' X'' Y'') ≫
        actHom Φ (h.trans h') h'' c d =
      (C.assoc h h' h'' _ _ _).hom ≫
        C.mulLeft h (h'.trans h'') (Φ.obj h X Y) (actHom Φ h' h'' a' b') ≫
          actHom Φ h (h'.trans h'') c' d' := by
  have nl := mulHom_actHom Φ (h.trans h') h'' a b (𝟙 X'') (𝟙 Y'') c d
  have nr := mulHom_actHom Φ h (h'.trans h'') (𝟙 X) (𝟙 Y) a' b' c' d'
  rw [Φ.map_id, C.mulHom_id_right, A.mulHom_id_right, B.mulHom_id_right] at nl
  rw [Φ.map_id, C.mulHom_id_left, A.mulHom_id_left, B.mulHom_id_left] at nr
  rw [show actHom Φ h h' a b = (Φ.interchange h h' X Y X' Y').hom ≫ Φ.map (h.trans h') a b
      from rfl, show actHom Φ h' h'' a' b' =
        (Φ.interchange h' h'' X' Y' X'' Y'').hom ≫ Φ.map (h'.trans h'') a' b' from rfl,
    Collage.mulRight_comp, Collage.mulLeft_comp]
  simp only [Category.assoc]
  erw [nl, nr]
  simp only [actHom, hA, hB]
  have e := Φ.interchange_assoc h h' h'' X Y X' Y' X'' Y''
  rw [← Φ.map_comp]
  erw [reassoc_of% e]

/-- The operation of a unit on the left is the left unitor. -/
theorem actHom_lu (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) :
    C.mulRight le_rfl h (Φ.unitIso i).hom (Φ.obj h X Y) ≫
        actHom Φ le_rfl h (A.lu h X).hom (B.lu h Y).hom =
      (C.lu h (Φ.obj h X Y)).hom :=
  Φ.interchange_lu h X Y

/-- The operation of a unit on the right is the right unitor. -/
theorem actHom_ru (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) :
    C.mulLeft h le_rfl (Φ.obj h X Y) (Φ.unitIso j).hom ≫
        actHom Φ h le_rfl (A.ru h X).hom (B.ru h Y).hom =
      (C.ru h (Φ.obj h X Y)).hom :=
  Φ.interchange_ru h X Y

end BraidedDualizability.BrTensModel

end
