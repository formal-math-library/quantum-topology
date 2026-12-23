import Canon.PrTensor.Presentation.Proofs.Model.InterchangeCollage
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneProduct

/-!
# Two families of products that commute

A square of products of collages is what a product of planes gives at two adjacent intervals of
the second preorder: three products along the colours, three along the second preorder, and an
exchange between them. If morphisms of collages are products along the colours and, at the
factors, along the second preorder, then a natural comparison along the second preorder at the
products which has the right values on pairs is compatible with composition and units. So the
interchange law of a product of morphisms of planes follows from those of its factors.

## Main definitions

* `BraidedDualizability.BrTensModel.ProductSquare`: two families of products with an exchange.

## Main results

* `BraidedDualizability.BrTensModel.exists_productHom_of_pairs`: the comparison at the products.
-/

noncomputable section

open Canon CategoryTheory Limits
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- A comparison of products of collages which is natural commutes with composition as soon as it
does so on cells of bases of the two factors. -/
theorem iso_comp_ext {A B C A' B' C' : Collage k P} {Φ : CollageProduct A B C}
    {Φ' : CollageProduct A' B' C'} {F : CollageHom A A'} {G : CollageHom B B'}
    {H : CollageHom C C'}
    (e : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      Φ'.obj h ((F.app i j h).obj X) ((G.app i j h).obj Y) ≅ (H.app i j h).obj (Φ.obj h X Y))
    (he : ∀ {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X') {Y Y' : B.Cell i j h}
      (g : Y ⟶ Y'), Φ'.map h ((F.app i j h).map f) ((G.app i j h).map g) ≫ (e h X' Y').hom =
        (e h X Y).hom ≫ (H.app i j h).map (Φ.map h f g))
    {E E' : ∀ i j : P, i ≤ j → Type (u + 1)} [∀ i j h, Category.{u} (E i j h)]
    [∀ i j h, Category.{u} (E' i j h)] {a : ∀ i j h, E i j h ⥤ A.Cell i j h}
    {b : ∀ i j h, E' i j h ⥤ B.Cell i j h} (ha : ∀ i j h, IsBase k (a i j h))
    (hb : ∀ i j h, IsBase k (b i j h))
    (hgen : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : E i j h) (y : E' i j h) (x' : E j l h')
      (y' : E' j l h'),
      (Φ'.interchange h h' _ _ _ _).hom ≫
          Φ'.map (h.trans h') (F.μ h h' ((a i j h).obj x) ((a j l h').obj x')).hom
            (G.μ h h' ((b i j h).obj y) ((b j l h').obj y')).hom ≫ (e (h.trans h') _ _).hom =
        C'.mulHom h h' (e h ((a i j h).obj x) ((b i j h).obj y)).hom
            (e h' ((a j l h').obj x') ((b j l h').obj y')).hom ≫
          (H.μ h h' _ _).hom ≫ (H.app i l (h.trans h')).map (Φ.interchange h h' _ _ _ _).hom)
    {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h) (Y : B.Cell i j h)
    (X' : A.Cell j l h') (Y' : B.Cell j l h') :
    (Φ'.interchange h h' _ _ _ _).hom ≫
        Φ'.map (h.trans h') (F.μ h h' X X').hom (G.μ h h' Y Y').hom ≫ (e (h.trans h') _ _).hom =
      C'.mulHom h h' (e h X Y).hom (e h' X' Y').hom ≫ (H.μ h h' _ _).hom ≫
        (H.app i l (h.trans h')).map (Φ.interchange h h' X Y X' Y').hom := by
  let lhs : ∀ (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h'),
      C'.mul h h' (Φ'.obj h ((F.app i j h).obj X) ((G.app i j h).obj Y))
          (Φ'.obj h' ((F.app j l h').obj X') ((G.app j l h').obj Y')) ⟶
        (H.app i l (h.trans h')).obj (Φ.obj (h.trans h') (A.mul h h' X X') (B.mul h h' Y Y')) :=
    fun X Y X' Y' ↦ (Φ'.interchange h h' _ _ _ _).hom ≫
      Φ'.map (h.trans h') (F.μ h h' X X').hom (G.μ h h' Y Y').hom ≫
        (e (h.trans h') (A.mul h h' X X') (B.mul h h' Y Y')).hom
  let rhs : ∀ (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h'),
      C'.mul h h' (Φ'.obj h ((F.app i j h).obj X) ((G.app i j h).obj Y))
          (Φ'.obj h' ((F.app j l h').obj X') ((G.app j l h').obj Y')) ⟶
        (H.app i l (h.trans h')).obj (Φ.obj (h.trans h') (A.mul h h' X X') (B.mul h h' Y Y')) :=
    fun X Y X' Y' ↦ C'.mulHom h h' (e h X Y).hom (e h' X' Y').hom ≫ (H.μ h h' _ _).hom ≫
      (H.app i l (h.trans h')).map (Φ.interchange h h' X Y X' Y').hom
  have hl : ∀ {X₁ X₂} (f : X₁ ⟶ X₂) {Y₁ Y₂} (g : Y₁ ⟶ Y₂) {X₁' X₂'} (f' : X₁' ⟶ X₂') {Y₁' Y₂'}
      (g' : Y₁' ⟶ Y₂'),
      C'.mulHom h h' (Φ'.map h ((F.app i j h).map f) ((G.app i j h).map g))
          (Φ'.map h' ((F.app j l h').map f') ((G.app j l h').map g')) ≫ lhs X₂ Y₂ X₂' Y₂' =
        lhs X₁ Y₁ X₁' Y₁' ≫ (H.app i l (h.trans h')).map
          (Φ.map (h.trans h') (A.mulHom h h' f f') (B.mulHom h h' g g')) := by
    intro X₁ X₂ f Y₁ Y₂ g X₁' X₂' f' Y₁' Y₂' g'
    simp only [lhs, Category.assoc]
    rw [reassoc_of% Φ'.interchange_naturality, Φ'.map_comp_assoc, F.μ_naturality, G.μ_naturality,
      ← Φ'.map_comp_assoc, he]
  have hr : ∀ {X₁ X₂} (f : X₁ ⟶ X₂) {Y₁ Y₂} (g : Y₁ ⟶ Y₂) {X₁' X₂'} (f' : X₁' ⟶ X₂') {Y₁' Y₂'}
      (g' : Y₁' ⟶ Y₂'),
      C'.mulHom h h' (Φ'.map h ((F.app i j h).map f) ((G.app i j h).map g))
          (Φ'.map h' ((F.app j l h').map f') ((G.app j l h').map g')) ≫ rhs X₂ Y₂ X₂' Y₂' =
        rhs X₁ Y₁ X₁' Y₁' ≫ (H.app i l (h.trans h')).map
          (Φ.map (h.trans h') (A.mulHom h h' f f') (B.mulHom h h' g g')) := by
    intro X₁ X₂ f Y₁ Y₂ g X₁' X₂' f' Y₁' Y₂' g'
    simp only [rhs, Category.assoc]
    rw [C'.mulHom_comp_assoc, he, he, ← C'.mulHom_comp_assoc, reassoc_of% H.μ_naturality,
      ← Functor.map_comp, ← Functor.map_comp, Φ.interchange_naturality]
  change lhs X Y X' Y' = rhs X Y X' Y'
  refine (ha i j h).app_eq
    ((F.cocontinuous i j h).comp ((Φ'.cocontinuous_right i j h ((G.app i j h).obj Y)).comp
      (C'.cocontinuous_right h h' (Φ'.obj h' ((F.app j l h').obj X') ((G.app j l h').obj Y')))))
    ((A.cocontinuous_right h h' X').comp ((Φ.cocontinuous_right i l _ (B.mul h h' Y Y')).comp
      (H.cocontinuous i l _)))
    (lhs · Y X' Y') (rhs · Y X' Y') (fun f ↦ ?_) (fun f ↦ ?_) (fun x ↦ ?_) X
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] using hl f (𝟙 Y) (𝟙 X') (𝟙 Y')
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] using hr f (𝟙 Y) (𝟙 X') (𝟙 Y')
  refine (hb i j h).app_eq
    ((G.cocontinuous i j h).comp
      ((Φ'.cocontinuous_left i j h ((F.app i j h).obj ((a i j h).obj x))).comp
      (C'.cocontinuous_right h h' (Φ'.obj h' ((F.app j l h').obj X') ((G.app j l h').obj Y')))))
    ((B.cocontinuous_right h h' Y').comp
      ((Φ.cocontinuous_left i l _ (A.mul h h' ((a i j h).obj x) X')).comp (H.cocontinuous i l _)))
    (fun Y ↦ lhs _ Y X' Y') (fun Y ↦ rhs _ Y X' Y') (fun g ↦ ?_) (fun g ↦ ?_) (fun y ↦ ?_) Y
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] using
      hl (𝟙 ((a i j h).obj x)) g (𝟙 X') (𝟙 Y')
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] using
      hr (𝟙 ((a i j h).obj x)) g (𝟙 X') (𝟙 Y')
  refine (ha j l h').app_eq
    ((F.cocontinuous j l h').comp ((Φ'.cocontinuous_right j l h' ((G.app j l h').obj Y')).comp
      (C'.cocontinuous_left h h' (Φ'.obj h ((F.app i j h).obj ((a i j h).obj x))
        ((G.app i j h).obj ((b i j h).obj y))))))
    ((A.cocontinuous_left h h' ((a i j h).obj x)).comp
      ((Φ.cocontinuous_right i l _ (B.mul h h' ((b i j h).obj y) Y')).comp
        (H.cocontinuous i l _)))
    (fun X' ↦ lhs _ _ X' Y') (fun X' ↦ rhs _ _ X' Y') (fun f ↦ ?_) (fun f ↦ ?_) (fun x' ↦ ?_) X'
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] using
      hl (𝟙 ((a i j h).obj x)) (𝟙 ((b i j h).obj y)) f (𝟙 Y')
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] using
      hr (𝟙 ((a i j h).obj x)) (𝟙 ((b i j h).obj y)) f (𝟙 Y')
  refine (hb j l h').app_eq
    ((G.cocontinuous j l h').comp
      ((Φ'.cocontinuous_left j l h' ((F.app j l h').obj ((a j l h').obj x'))).comp
      (C'.cocontinuous_left h h' (Φ'.obj h ((F.app i j h).obj ((a i j h).obj x))
        ((G.app i j h).obj ((b i j h).obj y))))))
    ((B.cocontinuous_left h h' ((b i j h).obj y)).comp
      ((Φ.cocontinuous_left i l _ (A.mul h h' ((a i j h).obj x) ((a j l h').obj x'))).comp
        (H.cocontinuous i l _)))
    (fun Y' ↦ lhs _ _ _ Y') (fun Y' ↦ rhs _ _ _ Y') (fun g ↦ ?_) (fun g ↦ ?_)
    (fun y' ↦ hgen h h' x y x' y') Y'
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] using
      hl (𝟙 ((a i j h).obj x)) (𝟙 ((b i j h).obj y)) (𝟙 ((a j l h').obj x')) g
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] using
      hr (𝟙 ((a i j h).obj x)) (𝟙 ((b i j h).obj y)) (𝟙 ((a j l h').obj x')) g

/-- Products along the colours at three places and products along the second preorder of the
factors and of the results, with an exchange between the two. -/
structure ProductSquare {A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂ : Collage k P}
    (ΨA : CollageProduct A₀ A₁ A₂) (ΨB : CollageProduct B₀ B₁ B₂) (ΨC : CollageProduct C₀ C₁ C₂)
    (Φ₀ : CollageProduct A₀ B₀ C₀) (Φ₁ : CollageProduct A₁ B₁ C₁)
    (Φ₂ : CollageProduct A₂ B₂ C₂) where
  /-- The exchange. -/
  iso : ∀ {i j : P} (h : i ≤ j) (X : A₀.Cell i j h) (Y : B₀.Cell i j h) (X' : A₁.Cell i j h)
    (Y' : B₁.Cell i j h),
    ΨC.obj h (Φ₀.obj h X Y) (Φ₁.obj h X' Y') ≅ Φ₂.obj h (ΨA.obj h X X') (ΨB.obj h Y Y')
  /-- It is natural. -/
  iso_naturality : ∀ {i j : P} (h : i ≤ j) {X₁ X₂ : A₀.Cell i j h} (f : X₁ ⟶ X₂)
    {Y₁ Y₂ : B₀.Cell i j h} (g : Y₁ ⟶ Y₂) {X₁' X₂' : A₁.Cell i j h} (f' : X₁' ⟶ X₂')
    {Y₁' Y₂' : B₁.Cell i j h} (g' : Y₁' ⟶ Y₂'),
    ΨC.map h (Φ₀.map h f g) (Φ₁.map h f' g') ≫ (iso h X₂ Y₂ X₂' Y₂').hom =
      (iso h X₁ Y₁ X₁' Y₁').hom ≫ Φ₂.map h (ΨA.map h f f') (ΨB.map h g g')
  /-- It commutes with the exchanges against composition. -/
  iso_comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A₀.Cell i j h) (Y : B₀.Cell i j h)
    (X' : A₁.Cell i j h) (Y' : B₁.Cell i j h) (Z : A₀.Cell j l h') (W : B₀.Cell j l h')
    (Z' : A₁.Cell j l h') (W' : B₁.Cell j l h'),
    (ΨC.interchange h h' (Φ₀.obj h X Y) (Φ₁.obj h X' Y') (Φ₀.obj h' Z W)
          (Φ₁.obj h' Z' W')).hom ≫
        ΨC.map (h.trans h') (Φ₀.interchange h h' X Y Z W).hom
            (Φ₁.interchange h h' X' Y' Z' W').hom ≫
          (iso (h.trans h') (A₀.mul h h' X Z) (B₀.mul h h' Y W) (A₁.mul h h' X' Z')
            (B₁.mul h h' Y' W')).hom =
      C₂.mulHom h h' (iso h X Y X' Y').hom (iso h' Z W Z' W').hom ≫
        (Φ₂.interchange h h' (ΨA.obj h X X') (ΨB.obj h Y Y') (ΨA.obj h' Z Z')
            (ΨB.obj h' W W')).hom ≫
          Φ₂.map (h.trans h') (ΨA.interchange h h' X X' Z Z').hom
            (ΨB.interchange h h' Y Y' W W').hom
  /-- It respects units. -/
  iso_unit : ∀ i : P,
    (ΨC.unitIso i).hom ≫ ΨC.map le_rfl (Φ₀.unitIso i).hom (Φ₁.unitIso i).hom ≫
        (iso le_rfl (A₀.unit i) (B₀.unit i) (A₁.unit i) (B₁.unit i)).hom =
      (Φ₂.unitIso i).hom ≫ Φ₂.map le_rfl (ΨA.unitIso i).hom (ΨB.unitIso i).hom

/-- A product of planes gives a square at two adjacent intervals. -/
def ProductSquare.ofPlaneProduct {Q : Type} [Preorder Q] {A B C : Plane k P Q}
    (Φ : PlaneProduct A B C) {p q r : Q} (g : p ≤ q) (g' : q ≤ r) :
    ProductSquare (A.vprod g g') (B.vprod g g') (C.vprod g g') (Φ.row p q g) (Φ.row q r g')
      (Φ.row p r (g.trans g')) where
  iso h := Φ.vinterchange g g' h
  iso_naturality h := Φ.vinterchange_naturality g g' h
  iso_comp h h' := Φ.vinterchange_comp g g' h h'
  iso_unit i := Φ.vinterchange_unit g g' i

variable {A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂ A₀' A₁' A₂' B₀' B₁' B₂' C₀' C₁' C₂' : Collage k P}
  {ΨA : CollageProduct A₀ A₁ A₂} {ΨB : CollageProduct B₀ B₁ B₂} {ΨC : CollageProduct C₀ C₁ C₂}
  {Φ₀ : CollageProduct A₀ B₀ C₀} {Φ₁ : CollageProduct A₁ B₁ C₁} {Φ₂ : CollageProduct A₂ B₂ C₂}
  {ΨA' : CollageProduct A₀' A₁' A₂'} {ΨB' : CollageProduct B₀' B₁' B₂'}
  {ΨC' : CollageProduct C₀' C₁' C₂'}
  {Φ₀' : CollageProduct A₀' B₀' C₀'} {Φ₁' : CollageProduct A₁' B₁' C₁'}
  {Φ₂' : CollageProduct A₂' B₂' C₂'}
  {F₀ : CollageHom A₀ A₀'} {F₁ : CollageHom A₁ A₁'} {F₂ : CollageHom A₂ A₂'}
  {G₀ : CollageHom B₀ B₀'} {G₁ : CollageHom B₁ B₁'} {G₂ : CollageHom B₂ B₂'}
  {H₀ : CollageHom C₀ C₀'} {H₁ : CollageHom C₁ C₁'} {H₂ : CollageHom C₂ C₂'}

/-- In a square whose morphisms at the products are products of those at the factors, a natural
comparison at the products with the right values on pairs commutes with composition and units. -/
theorem exists_productHom_of_pairs (s : ProductSquare ΨA ΨB ΨC Φ₀ Φ₁ Φ₂)
    (s' : ProductSquare ΨA' ΨB' ΨC' Φ₀' Φ₁' Φ₂') (hb₀ : ∀ i j h, IsBase k (Φ₀.pairs i j h))
    (hb₁ : ∀ i j h, IsBase k (Φ₁.pairs i j h))
    (p₀ : CollageProductHom Φ₀ Φ₀' F₀ G₀ H₀) (p₁ : CollageProductHom Φ₁ Φ₁' F₁ G₁ H₁)
    (p₂ : CollageProductHom Φ₂ Φ₂' F₂ G₂ H₂)
    (qA : CollageProductHom ΨA ΨA' F₀ F₁ F₂) (qB : CollageProductHom ΨB ΨB' G₀ G₁ G₂)
    (e : ∀ {i j : P} (h : i ≤ j) (X : C₀.Cell i j h) (Y : C₁.Cell i j h),
      ΨC'.obj h ((H₀.app i j h).obj X) ((H₁.app i j h).obj Y) ≅
        (H₂.app i j h).obj (ΨC.obj h X Y))
    (he : ∀ {i j : P} (h : i ≤ j) {X X' : C₀.Cell i j h} (f : X ⟶ X') {Y Y' : C₁.Cell i j h}
      (g : Y ⟶ Y'), ΨC'.map h ((H₀.app i j h).map f) ((H₁.app i j h).map g) ≫ (e h X' Y').hom =
        (e h X Y).hom ≫ (H₂.app i j h).map (ΨC.map h f g))
    (hpairs : ∀ {i j : P} (h : i ≤ j) (X : A₀.Cell i j h) (Y : B₀.Cell i j h)
      (X' : A₁.Cell i j h) (Y' : B₁.Cell i j h),
      ΨC'.map h (p₀.iso h X Y).hom (p₁.iso h X' Y').hom ≫ (e h _ _).hom ≫
          (H₂.app i j h).map (s.iso h X Y X' Y').hom =
        (s'.iso h _ _ _ _).hom ≫ Φ₂'.map h (qA.iso h X X').hom (qB.iso h Y Y').hom ≫
          (p₂.iso h _ _).hom) :
    ∃ q : CollageProductHom ΨC ΨC' H₀ H₁ H₂, ∀ {i j : P} (h : i ≤ j) (X : C₀.Cell i j h)
      (Y : C₁.Cell i j h), q.iso h X Y = e h X Y := by
  refine ⟨{
    iso := fun {i j} h X Y ↦ e h X Y
    iso_naturality := fun {i j} h {X X'} f {Y Y'} g ↦ he h f g
    iso_comp := fun {i j l} h h' X Y X' Y' ↦ iso_comp_ext (fun h X Y ↦ e h X Y)
      (fun {i j} h {X X'} f {Y Y'} g ↦ he h f g) hb₀ hb₁ ?_ h h' X Y X' Y'
    iso_unit := fun i ↦ ?_ }, fun h X Y ↦ rfl⟩
  · intro i j l h h' x y z w
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    obtain ⟨c, d⟩ := z
    obtain ⟨c', d'⟩ := w
    change (ΨC'.interchange h h' _ _ _ _).hom ≫ ΨC'.map (h.trans h')
        (H₀.μ h h' (Φ₀.obj h a b) (Φ₀.obj h' c d)).hom
        (H₁.μ h h' (Φ₁.obj h a' b') (Φ₁.obj h' c' d')).hom ≫ (e (h.trans h') _ _).hom =
      C₂'.mulHom h h' (e h (Φ₀.obj h a b) (Φ₁.obj h a' b')).hom
          (e h' (Φ₀.obj h' c d) (Φ₁.obj h' c' d')).hom ≫
        (H₂.μ h h' _ _).hom ≫ (H₂.app i l (h.trans h')).map (ΨC.interchange h h' _ _ _ _).hom
    have : IsIso (C₂'.mulHom h h' (ΨC'.map h (p₀.iso h a b).hom (p₁.iso h a' b').hom)
        (ΨC'.map h' (p₀.iso h' c d).hom (p₁.iso h' c' d').hom)) :=
      (C₂'.mulIso h h' (ΨC'.mapIso h (p₀.iso h a b) (p₁.iso h a' b'))
        (ΨC'.mapIso h' (p₀.iso h' c d) (p₁.iso h' c' d'))).isIso_hom
    have : IsIso (ΨC.map (h.trans h') (Φ₀.interchange h h' a b c d).hom
        (Φ₁.interchange h h' a' b' c' d').hom) :=
      (ΨC.mapIso (h.trans h') (Φ₀.interchange h h' a b c d)
        (Φ₁.interchange h h' a' b' c' d')).isIso_hom
    rw [← cancel_epi (C₂'.mulHom h h' (ΨC'.map h (p₀.iso h a b).hom (p₁.iso h a' b').hom)
        (ΨC'.map h' (p₀.iso h' c d).hom (p₁.iso h' c' d').hom)),
      ← cancel_mono ((H₂.app i l (h.trans h')).map (ΨC.map (h.trans h')
          (Φ₀.interchange h h' a b c d).hom (Φ₁.interchange h h' a' b' c' d').hom ≫
        (s.iso (h.trans h') (A₀.mul h h' a c) (B₀.mul h h' b d) (A₁.mul h h' a' c')
          (B₁.mul h h' b' d')).hom))]
    simp only [Category.assoc]
    -- the left hand side
    rw [Functor.map_comp, ← reassoc_of% (he (h.trans h') (Φ₀.interchange h h' a b c d).hom
        (Φ₁.interchange h h' a' b' c' d').hom),
      reassoc_of% ΨC'.interchange_naturality, ΨC'.map_comp_assoc, ΨC'.map_comp_assoc]
    simp only [Category.assoc]
    rw [← p₀.iso_comp, ← p₁.iso_comp]
    simp only [← CollageProduct.map_comp, Category.assoc]
    rw [hpairs, reassoc_of% s'.iso_naturality, reassoc_of% s'.iso_comp,
      Φ₂'.map_comp_assoc, Φ₂'.map_comp_assoc]
    simp only [Category.assoc]
    rw [qA.iso_comp, qB.iso_comp]
    -- the right hand side
    rw [← Functor.map_comp, ← Functor.map_comp, s.iso_comp, Functor.map_comp, Functor.map_comp,
      ← reassoc_of% H₂.μ_naturality, C₂'.mulHom_comp_assoc, C₂'.mulHom_comp_assoc]
    simp only [Category.assoc]
    rw [hpairs, hpairs]
    simp only [← Collage.mulHom_comp, ← CollageProduct.map_comp, Category.assoc]
    rw [p₂.iso_naturality, ← reassoc_of% p₂.iso_comp]
    exact congrArg (_ ≫ ·) ((reassoc_of% Φ₂'.interchange_naturality h h' _ _ _ _) _).symm
  · have : IsIso (ΨC.map le_rfl (Φ₀.unitIso i).hom (Φ₁.unitIso i).hom) :=
      (ΨC.mapIso le_rfl (Φ₀.unitIso i) (Φ₁.unitIso i)).isIso_hom
    rw [← cancel_mono ((H₂.app i i le_rfl).map (ΨC.map le_rfl (Φ₀.unitIso i).hom
          (Φ₁.unitIso i).hom ≫ (s.iso le_rfl _ _ _ _).hom))]
    simp only [Category.assoc]
    rw [Functor.map_comp, ← reassoc_of% (he le_rfl (Φ₀.unitIso i).hom (Φ₁.unitIso i).hom),
      ΨC'.map_comp_assoc, ← p₀.iso_unit, ← p₁.iso_unit]
    simp only [← CollageProduct.map_comp, Category.assoc]
    rw [hpairs, reassoc_of% s'.iso_naturality, reassoc_of% s'.iso_unit, Φ₂'.map_comp_assoc,
      Φ₂'.map_comp_assoc]
    simp only [Category.assoc]
    rw [qA.iso_unit, qB.iso_unit, ← Functor.map_comp, ← Functor.map_comp, s.iso_unit,
      Functor.map_comp, ← reassoc_of% p₂.iso_unit]
    simp only [← CollageProduct.map_comp, Category.assoc]
    rw [p₂.iso_naturality]

end BraidedDualizability.BrTensModel

end
