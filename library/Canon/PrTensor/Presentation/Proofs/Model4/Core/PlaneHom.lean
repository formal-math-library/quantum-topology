import Canon.PrTensor.Presentation.Proofs.Model4.Core.Plane
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom

/-!
# Morphisms of planes

A morphism of planes is a morphism of collages on every row, with comparisons of the compositions
and of the units along `Q`, and an equivalence on every box degenerate in `Q`. Hence every column
gives a morphism of collages too. Composition is strictly associative and unital, and morphisms
restrict along monotone maps of both preorders.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneHom`: morphisms of planes.
* `BraidedDualizability.BrTensModel.PlaneHom.col`: the morphism of collages of a column.
* `BraidedDualizability.BrTensModel.PlaneHom.comp`: composition.
* `BraidedDualizability.BrTensModel.PlaneHom.restrict`: restriction along monotone maps.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P P' Q Q' : Type} [Preorder P] [Preorder P'] [Preorder Q]
  [Preorder Q']

set_option genSizeOf false in
set_option genInjectivity false in
/-- A morphism of planes: morphisms of the rows with comparisons of compositions and units along
`Q`, an equivalence on the boxes degenerate in `Q`. -/
structure PlaneHom (A B : Plane k P Q) where
  /-- The morphism of collages on a row. -/
  row : ∀ (p q : Q) (g : p ≤ q), CollageHom (A.row p q g) (B.row p q g)
  /-- The comparison of compositions along `Q`. -/
  vμ : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : A.Cell i j h p q g) (Y : A.Cell i j h q r g'),
    B.vmul g g' h (((row p q g).app i j h).obj X) (((row q r g').app i j h).obj Y) ≅
      ((row p r (g.trans g')).app i j h).obj (A.vmul g g' h X Y)
  /-- The comparison of units along `Q`. -/
  vε : ∀ (p : Q) {i j : P} (h : i ≤ j),
    (B.vpoint p).cell i j h ≅ ((row p p le_rfl).app i j h).obj ((A.vpoint p).cell i j h)
  /-- On a box degenerate in `Q` it is an equivalence. -/
  vequiv : ∀ (p : Q) (i j : P) (h : i ≤ j), ((row p p le_rfl).app i j h).IsEquivalence
  /-- The comparison of compositions is natural in the first variable. -/
  vμ_naturality_left : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    {X X' : A.Cell i j h p q g} (f : X ⟶ X') (Y : A.Cell i j h q r g'),
    (((B.vprod g g').functor i j h).map (((row p q g).app i j h).map f)).app
          (((row q r g').app i j h).obj Y) ≫ (vμ g g' h X' Y).hom =
      (vμ g g' h X Y).hom ≫ ((row p r (g.trans g')).app i j h).map
        ((((A.vprod g g').functor i j h).map f).app Y)
  /-- The comparison of compositions is natural in the second variable. -/
  vμ_naturality_right : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : A.Cell i j h p q g) {Y Y' : A.Cell i j h q r g'} (f : Y ⟶ Y'),
    (((B.vprod g g').functor i j h).obj (((row p q g).app i j h).obj X)).map
          (((row q r g').app i j h).map f) ≫ (vμ g g' h X Y').hom =
      (vμ g g' h X Y).hom ≫ ((row p r (g.trans g')).app i j h).map
        ((((A.vprod g g').functor i j h).obj X).map f)
  /-- The comparison of compositions along `Q` commutes with composition along `P`. -/
  vμ_comp : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : A.Cell i j h p q g) (Y : A.Cell i j h q r g') (X' : A.Cell j l h' p q g)
    (Y' : A.Cell j l h' q r g'),
    ((B.vprod g g').interchange h h' _ _ _ _).hom ≫
        (B.vprod g g').map (h.trans h') ((row p q g).μ h h' X X').hom
          ((row q r g').μ h h' Y Y').hom ≫ (vμ g g' (h.trans h') _ _).hom =
      (B.row p r (g.trans g')).mulHom h h' (vμ g g' h X Y).hom (vμ g g' h' X' Y').hom ≫
        ((row p r (g.trans g')).μ h h' _ _).hom ≫
          ((row p r (g.trans g')).app i l (h.trans h')).map
            ((A.vprod g g').interchange h h' X Y X' Y').hom
  /-- The comparison of compositions along `Q` respects units along `P`. -/
  vμ_unit : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (i : P),
    ((B.vprod g g').unitIso i).hom ≫
        (B.vprod g g').map le_rfl ((row p q g).ε i).hom ((row q r g').ε i).hom ≫
          (vμ g g' le_rfl _ _).hom =
      ((row p r (g.trans g')).ε i).hom ≫
        ((row p r (g.trans g')).app i i le_rfl).map ((A.vprod g g').unitIso i).hom
  /-- The comparison of units along `Q` commutes with composition along `P`. -/
  vε_comp : ∀ (p : Q) {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    ((B.vpoint p).compIso h h').hom ≫ (vε p (h.trans h')).hom =
      (B.row p p le_rfl).mulHom h h' (vε p h).hom (vε p h').hom ≫
        ((row p p le_rfl).μ h h' _ _).hom ≫
          ((row p p le_rfl).app i l (h.trans h')).map ((A.vpoint p).compIso h h').hom
  /-- The comparison of units along `Q` respects units along `P`. -/
  vε_unit : ∀ (p : Q) (i : P),
    ((B.vpoint p).unitIso i).hom ≫ (vε p le_rfl).hom =
      ((row p p le_rfl).ε i).hom ≫
        ((row p p le_rfl).app i i le_rfl).map ((A.vpoint p).unitIso i).hom
  /-- The comparison of compositions along `Q` is associative. -/
  vμ_assoc : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P} (h : i ≤ j)
    (X : A.Cell i j h p q g) (Y : A.Cell i j h q r g') (Z : A.Cell i j h r s g''),
    (((B.vprod (g.trans g') g'').functor i j h).map (vμ g g' h X Y).hom).app
          (((row r s g'').app i j h).obj Z) ≫
        (vμ (g.trans g') g'' h (A.vmul g g' h X Y) Z).hom ≫
          ((row p s ((g.trans g').trans g'')).app i j h).map (A.vassoc g g' g'' h X Y Z).hom =
      (B.vassoc g g' g'' h _ _ _).hom ≫
        (((B.vprod g (g'.trans g'')).functor i j h).obj (((row p q g).app i j h).obj X)).map
            (vμ g' g'' h Y Z).hom ≫
          (vμ g (g'.trans g'') h X (A.vmul g' g'' h Y Z)).hom
  /-- The comparison of compositions along `Q` is unital on the left. -/
  vμ_lu : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g),
    (((B.vprod le_rfl g).functor i j h).map (vε p h).hom).app (((row p q g).app i j h).obj X) ≫
        (vμ le_rfl g h ((A.vpoint p).cell i j h) X).hom ≫
          ((row p q g).app i j h).map ((A.vleftUnitor g h).hom.app X) =
      (B.vleftUnitor g h).hom.app (((row p q g).app i j h).obj X)
  /-- The comparison of compositions along `Q` is unital on the right. -/
  vμ_ru : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g),
    (((B.vprod g le_rfl).functor i j h).obj (((row p q g).app i j h).obj X)).map (vε q h).hom ≫
        (vμ g le_rfl h X ((A.vpoint q).cell i j h)).hom ≫
          ((row p q g).app i j h).map ((A.vrightUnitor g h).hom.app X) =
      (B.vrightUnitor g h).hom.app (((row p q g).app i j h).obj X)

namespace PlaneHom

variable {A B C D : Plane k P Q}

/-- The functor of a morphism of planes on a box. -/
abbrev box (F : PlaneHom A B) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) :
    A.Cell i j h p q g ⥤ B.Cell i j h p q g :=
  (F.row p q g).app i j h

/-- The morphism of collages of a column. -/
def col (F : PlaneHom A B) (i j : P) (h : i ≤ j) : CollageHom (A.col i j h) (B.col i j h) where
  app _ _ g := F.box g h
  cocontinuous p q g := (F.row p q g).cocontinuous i j h
  isEquivalence p := F.vequiv p i j h
  μ g g' X Y := F.vμ g g' h X Y
  ε p := F.vε p h
  μ_naturality_left g g' _ _ f Y := F.vμ_naturality_left g g' h f Y
  μ_naturality_right g g' X _ _ f := F.vμ_naturality_right g g' h X f
  μ_assoc g g' g'' X Y Z := F.vμ_assoc g g' g'' h X Y Z
  μ_lu g X := F.vμ_lu g h X
  μ_ru g X := F.vμ_ru g h X

/-- The comparison of compositions along `Q` is natural. -/
@[reassoc]
theorem vμ_naturality (F : PlaneHom A B) {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P}
    (h : i ≤ j) {X X' : A.Cell i j h p q g} (f : X ⟶ X') {Y Y' : A.Cell i j h q r g'}
    (f' : Y ⟶ Y') :
    (B.vprod g g').map h ((F.box g h).map f) ((F.box g' h).map f') ≫ (F.vμ g g' h X' Y').hom =
      (F.vμ g g' h X Y).hom ≫ (F.box (g.trans g') h).map ((A.vprod g g').map h f f') :=
  (F.col i j h).μ_naturality g g' f f'

/-- On the composites along `Q` a morphism of planes is a product of the morphisms of the rows. -/
def prodHom (F : PlaneHom A B) {p q r : Q} (g : p ≤ q) (g' : q ≤ r) :
    CollageProductHom (A.vprod g g') (B.vprod g g') (F.row p q g) (F.row q r g')
      (F.row p r (g.trans g')) where
  iso h X Y := F.vμ g g' h X Y
  iso_naturality h _ _ f _ _ f' := F.vμ_naturality g g' h f f'
  iso_comp h h' X Y X' Y' := F.vμ_comp g g' h h' X Y X' Y'
  iso_unit i := F.vμ_unit g g' i

/-- Morphisms with equal rows and equal comparisons are equal. -/
theorem ext_of_comparisons {F G : PlaneHom A B} (row : F.row = G.row)
    (hμ : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
      (X : A.Cell i j h p q g) (Y : A.Cell i j h q r g'),
      HEq (F.vμ g g' h X Y) (G.vμ g g' h X Y))
    (hε : ∀ (p : Q) {i j : P} (h : i ≤ j), HEq (F.vε p h) (G.vε p h)) : F = G := by
  obtain ⟨Fr, Fμ, Fε⟩ := F
  obtain ⟨Gr, Gμ, Gε⟩ := G
  cases row
  obtain rfl : @Fμ = @Gμ := by
    funext p q r g g' i j h X Y
    exact eq_of_heq (hμ g g' h X Y)
  obtain rfl : @Fε = @Gε := by
    funext p i j h
    exact eq_of_heq (hε p h)
  rfl

/-- Morphisms between equal planes are equal if their rows and comparisons are. -/
theorem heq_of_heq {A₁ B₁ A₂ B₂ : Plane k P Q} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {F : PlaneHom A₁ B₁} {G : PlaneHom A₂ B₂}
    (row : ∀ p q g, HEq (F.row p q g) (G.row p q g))
    (hμ : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
      (X : A₁.Cell i j h p q g) (Y : A₁.Cell i j h q r g') (X' : A₂.Cell i j h p q g)
      (Y' : A₂.Cell i j h q r g'), HEq X X' → HEq Y Y' →
        HEq (F.vμ g g' h X Y) (G.vμ g g' h X' Y'))
    (hε : ∀ (p : Q) {i j : P} (h : i ≤ j), HEq (F.vε p h) (G.vε p h)) : HEq F G := by
  subst hA hB
  exact heq_of_eq (ext_of_comparisons
    (funext fun p ↦ funext fun q ↦ funext fun g ↦ eq_of_heq (row p q g))
    (fun g g' _ _ h X Y ↦ hμ g g' h X Y X Y HEq.rfl HEq.rfl) hε)

variable (A) in
/-- The identity morphism. -/
def id : PlaneHom A A where
  row p q g := CollageHom.id (A.row p q g)
  vμ _ _ _ _ _ _ _ := Iso.refl _
  vε _ _ _ _ := Iso.refl _
  vequiv _ _ _ _ := inferInstanceAs (𝟭 _).IsEquivalence
  vμ_naturality_left g g' i j h :=
    (CollageHom.id (A.col i j h)).μ_naturality_left g g'
  vμ_naturality_right g g' i j h :=
    (CollageHom.id (A.col i j h)).μ_naturality_right g g'
  vμ_comp _ _ _ _ _ _ _ _ _ _ _ := by simp [CollageHom.id]
  vμ_unit _ _ _ := by simp [CollageHom.id]
  vε_comp _ _ _ _ _ _ := by simp [CollageHom.id]
  vε_unit _ _ := by simp [CollageHom.id]
  vμ_assoc g g' g'' i j h := (CollageHom.id (A.col i j h)).μ_assoc g g' g''
  vμ_lu g i j h := (CollageHom.id (A.col i j h)).μ_lu g
  vμ_ru g i j h := (CollageHom.id (A.col i j h)).μ_ru g

/-- The composite of two morphisms, the first applied first. -/
def comp (F : PlaneHom A B) (G : PlaneHom B C) : PlaneHom A C where
  row p q g := (F.row p q g).comp (G.row p q g)
  vμ g g' i j h X Y := G.vμ g g' h _ _ ≪≫ (G.box (g.trans g') h).mapIso (F.vμ g g' h X Y)
  vε p i j h := G.vε p h ≪≫ (G.box le_rfl h).mapIso (F.vε p h)
  vequiv p i j h := ((F.col i j h).comp (G.col i j h)).isEquivalence p
  vμ_naturality_left g g' i j h := ((F.col i j h).comp (G.col i j h)).μ_naturality_left g g'
  vμ_naturality_right g g' i j h := ((F.col i j h).comp (G.col i j h)).μ_naturality_right g g'
  vμ_assoc g g' g'' i j h := ((F.col i j h).comp (G.col i j h)).μ_assoc g g' g''
  vμ_lu g i j h := ((F.col i j h).comp (G.col i j h)).μ_lu g
  vμ_ru g i j h := ((F.col i j h).comp (G.col i j h)).μ_ru g
  vμ_comp {p q r} g g' {i j l} h h' X Y X' Y' := by
    change ((C.vprod g g').interchange h h' _ _ _ _).hom ≫
        (C.vprod g g').map (h.trans h')
          (((G.row p q g).μ h h' _ _).hom ≫
            (G.box g (h.trans h')).map ((F.row p q g).μ h h' X X').hom)
          (((G.row q r g').μ h h' _ _).hom ≫
            (G.box g' (h.trans h')).map ((F.row q r g').μ h h' Y Y').hom) ≫
        (G.vμ g g' (h.trans h') _ _).hom ≫ (G.box (g.trans g') (h.trans h')).map _ =
      (C.row p r (g.trans g')).mulHom h h'
          ((G.vμ g g' h _ _).hom ≫ (G.box (g.trans g') h).map _)
          ((G.vμ g g' h' _ _).hom ≫ (G.box (g.trans g') h').map _) ≫
        (((G.row p r (g.trans g')).μ h h' _ _).hom ≫
            (G.box (g.trans g') (h.trans h')).map _) ≫
          (G.box (g.trans g') (h.trans h')).map ((F.box (g.trans g') (h.trans h')).map _)
    rw [← CollageProduct.map_comp, Category.assoc,
      reassoc_of% (G.vμ_naturality g g' (h.trans h') _ _),
      reassoc_of% (G.vμ_comp g g' h h' _ _ _ _), ← Functor.map_comp, ← Functor.map_comp,
      F.vμ_comp g g' h h' X Y X' Y', Functor.map_comp, Functor.map_comp,
      ← (C.row p r (g.trans g')).mulHom_comp, Category.assoc, Category.assoc,
      (G.row p r (g.trans g')).μ_naturality_assoc]
  vμ_unit {p q r} g g' i := by
    change ((C.vprod g g').unitIso i).hom ≫ (C.vprod g g').map le_rfl
      (((G.row p q g).ε i).hom ≫ (G.box g le_rfl).map ((F.row p q g).ε i).hom)
      (((G.row q r g').ε i).hom ≫ (G.box g' le_rfl).map ((F.row q r g').ε i).hom) ≫
        (G.vμ g g' le_rfl _ _).hom ≫ (G.box (g.trans g') le_rfl).map _ =
      (((G.row p r (g.trans g')).ε i).hom ≫ (G.box (g.trans g') le_rfl).map _) ≫
        (G.box (g.trans g') le_rfl).map ((F.box (g.trans g') le_rfl).map _)
    rw [← CollageProduct.map_comp, Category.assoc, reassoc_of% (G.vμ_naturality g g' le_rfl _ _),
      reassoc_of% (G.vμ_unit g g' i), ← Functor.map_comp, ← Functor.map_comp, F.vμ_unit,
      Functor.map_comp, Category.assoc]
  vε_comp p {i j l} h h' := by
    change _ ≫ (G.vε p (h.trans h')).hom ≫
        (G.box le_rfl (h.trans h')).map (F.vε p (h.trans h')).hom =
      (C.row p p le_rfl).mulHom h h' (_ ≫ (G.box le_rfl h).map _)
          (_ ≫ (G.box le_rfl h').map _) ≫
        (_ ≫ (G.box le_rfl (h.trans h')).map _) ≫ (G.box le_rfl (h.trans h')).map _
    rw [reassoc_of% (G.vε_comp p h h'), ← Functor.map_comp, F.vε_comp, Functor.map_comp,
      Functor.map_comp, ← (C.row p p le_rfl).mulHom_comp, Category.assoc, Category.assoc,
      (G.row p p le_rfl).μ_naturality_assoc]
  vε_unit p i := by
    change _ ≫ (G.vε p le_rfl).hom ≫ (G.box le_rfl le_rfl).map (F.vε p le_rfl).hom =
      (_ ≫ (G.box le_rfl le_rfl).map ((F.row p p le_rfl).ε i).hom) ≫
        (G.box le_rfl le_rfl).map _
    rw [reassoc_of% (G.vε_unit p i), Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      F.vε_unit]

/-- Composition of morphisms is associative. -/
theorem comp_assoc (F : PlaneHom A B) (G : PlaneHom B C) (H : PlaneHom C D) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  refine ext_of_comparisons (funext fun p ↦ funext fun q ↦ funext fun g ↦
    CollageHom.comp_assoc _ _ _) (fun g g' _ _ h X Y ↦ heq_of_eq (Iso.ext ?_))
    fun p _ _ h ↦ heq_of_eq (Iso.ext ?_)
  · simp [comp, box, CollageHom.comp]
  · simp [comp, box, CollageHom.comp]

/-- The identity morphism is a unit on the left. -/
theorem id_comp (F : PlaneHom A B) : (id A).comp F = F := by
  refine ext_of_comparisons (funext fun p ↦ funext fun q ↦ funext fun g ↦
    CollageHom.id_comp _) (fun g g' _ _ h X Y ↦ heq_of_eq (Iso.ext ?_))
    fun p _ _ h ↦ heq_of_eq (Iso.ext ?_)
  · simp [comp, id, box, CollageHom.comp, CollageHom.id]
  · simp [comp, id, box, CollageHom.comp, CollageHom.id]

/-- The identity morphism is a unit on the right. -/
theorem comp_id (F : PlaneHom A B) : F.comp (id B) = F := by
  refine ext_of_comparisons (funext fun p ↦ funext fun q ↦ funext fun g ↦
    CollageHom.comp_id _) (fun g g' _ _ h X Y ↦ heq_of_eq (Iso.ext ?_))
    fun p _ _ h ↦ heq_of_eq (Iso.ext ?_)
  · simp [comp, id, box, CollageHom.comp, CollageHom.id]
  · simp [comp, id, box, CollageHom.comp, CollageHom.id]

/-- Restriction along monotone maps of both preorders. -/
def restrict (F : PlaneHom A B) (f : P' →o P) (e : Q' →o Q) :
    PlaneHom (A.restrict f e) (B.restrict f e) where
  row p q g := (F.row (e p) (e q) (e.monotone g)).restrict f
  vμ g g' _ _ h := F.vμ (e.monotone g) (e.monotone g') (f.monotone h)
  vε p _ _ h := F.vε (e p) (f.monotone h)
  vequiv p i j h := F.vequiv (e p) (f i) (f j) (f.monotone h)
  vμ_naturality_left g g' _ _ h :=
    F.vμ_naturality_left (e.monotone g) (e.monotone g') (f.monotone h)
  vμ_naturality_right g g' _ _ h :=
    F.vμ_naturality_right (e.monotone g) (e.monotone g') (f.monotone h)
  vμ_comp g g' _ _ _ h h' :=
    F.vμ_comp (e.monotone g) (e.monotone g') (f.monotone h) (f.monotone h')
  vμ_unit g g' i := F.vμ_unit (e.monotone g) (e.monotone g') (f i)
  vε_comp p _ _ _ h h' := F.vε_comp (e p) (f.monotone h) (f.monotone h')
  vε_unit p i := F.vε_unit (e p) (f i)
  vμ_assoc g g' g'' _ _ h :=
    F.vμ_assoc (e.monotone g) (e.monotone g') (e.monotone g'') (f.monotone h)
  vμ_lu g _ _ h := F.vμ_lu (e.monotone g) (f.monotone h)
  vμ_ru g _ _ h := F.vμ_ru (e.monotone g) (f.monotone h)

end PlaneHom

end BraidedDualizability.BrTensModel

end
