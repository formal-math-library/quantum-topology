import Canon.PrTensor.Presentation.Proofs.Model.CollageIcon
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHom

/-!
# Icons between morphisms of planes

An icon between morphisms of planes is a family of icons of the rows which commutes with the
comparisons of compositions and of units along `Q`. Icons compose vertically and horizontally and
restrict along monotone maps; an icon with invertible components is invertible.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneHom.Icon`: icons, forming a category.
* `BraidedDualizability.BrTensModel.PlaneHom.hcomp`: horizontal composition.
* `BraidedDualizability.BrTensModel.PlaneHom.IsIsoDiag`: invertibility on the degenerate boxes.
* `BraidedDualizability.BrTensModel.PlaneHom.isoMk`: an isomorphism from invertible components.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P P' Q Q' : Type} [Preorder P] [Preorder P'] [Preorder Q]
  [Preorder Q']

namespace PlaneHom

variable {A B C D : Plane k P Q}

/-- An icon between morphisms of planes. -/
@[ext]
structure Icon (F G : PlaneHom A B) where
  /-- The icon on a row. -/
  app : ∀ (p q : Q) (g : p ≤ q), F.row p q g ⟶ G.row p q g
  /-- It commutes with the comparisons of compositions along `Q`. -/
  vμ_comm : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : A.Cell i j h p q g) (Y : A.Cell i j h q r g'),
    (F.vμ g g' h X Y).hom ≫ ((app p r (g.trans g')).app i j h).app (A.vmul g g' h X Y) =
      (B.vprod g g').map h (((app p q g).app i j h).app X) (((app q r g').app i j h).app Y) ≫
        (G.vμ g g' h X Y).hom
  /-- It commutes with the comparisons of units along `Q`. -/
  vε_comm : ∀ (p : Q) {i j : P} (h : i ≤ j),
    (F.vε p h).hom ≫ ((app p p le_rfl).app i j h).app ((A.vpoint p).cell i j h) =
      (G.vε p h).hom

/-- Morphisms of planes and icons form a category. -/
instance category : Category (PlaneHom A B) where
  Hom := Icon
  id F :=
    { app := fun p q g ↦ 𝟙 (F.row p q g)
      vμ_comm := fun {p q r} g g' {i j} h X Y ↦ by
        change _ ≫ 𝟙 _ = (B.vprod g g').map h (𝟙 _) (𝟙 _) ≫ _
        rw [CollageProduct.map_id, Category.id_comp, Category.comp_id]
      vε_comm := fun p {i j} h ↦ Category.comp_id _ }
  comp {F G H} η θ :=
    { app := fun p q g ↦ η.app p q g ≫ θ.app p q g
      vμ_comm := fun {p q r} g g' {i j} h X Y ↦ by
        change _ ≫ _ ≫ _ = (B.vprod g g').map h (_ ≫ _) (_ ≫ _) ≫ _
        rw [reassoc_of% (η.vμ_comm g g' h X Y), θ.vμ_comm, ← CollageProduct.map_comp,
          Category.assoc]
      vε_comm := fun p {i j} h ↦ by
        change _ ≫ _ ≫ _ = _
        rw [reassoc_of% (η.vε_comm p h), θ.vε_comm] }
  id_comp η := Icon.ext (funext fun p ↦ funext fun q ↦ funext fun g ↦
    Category.id_comp (η.app p q g))
  comp_id η := Icon.ext (funext fun p ↦ funext fun q ↦ funext fun g ↦
    Category.comp_id (η.app p q g))
  assoc η θ ζ := Icon.ext (funext fun p ↦ funext fun q ↦ funext fun g ↦
    Category.assoc (η.app p q g) (θ.app p q g) (ζ.app p q g))

/-- Icons are equal if their icons on rows are. -/
@[ext]
theorem hom_ext {F G : PlaneHom A B} {η θ : F ⟶ G}
    (w : ∀ p q g, η.app p q g = θ.app p q g) : η = θ :=
  Icon.ext (funext fun p ↦ funext fun q ↦ funext fun g ↦ w p q g)

/-- The component of an icon at a cell. -/
abbrev Icon.cellApp {F G : PlaneHom A B} (η : F ⟶ G) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : A.Cell i j h p q g) : (F.box g h).obj X ⟶ (G.box g h).obj X :=
  ((η.app p q g).app i j h).app X

/-- Icons are equal if their components at all cells are. -/
theorem hom_ext_cell {F G : PlaneHom A B} {η θ : F ⟶ G}
    (w : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g),
      Icon.cellApp η g h X = Icon.cellApp θ g h X) : η = θ := by
  ext p q g : 1
  ext i j h X
  exact w g h X

/-- Icons between equal morphisms of equal planes are equal if their components are. -/
theorem icon_heq_of_heq {A₁ B₁ A₂ B₂ : Plane k P Q} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {F G : PlaneHom A₁ B₁} {F' G' : PlaneHom A₂ B₂} (hF : HEq F F') (hG : HEq G G')
    {η : F ⟶ G} {θ : F' ⟶ G'} (app : ∀ p q g, HEq (η.app p q g) (θ.app p q g)) : HEq η θ := by
  subst hA hB
  cases hF
  cases hG
  exact heq_of_eq (hom_ext fun p q g ↦ eq_of_heq (app p q g))

/-- The component of an identity icon. -/
theorem cellApp_id (F : PlaneHom A B) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : A.Cell i j h p q g) : Icon.cellApp (𝟙 F) g h X = 𝟙 _ := rfl

/-- The component of a composite of icons. -/
theorem cellApp_comp {F G H : PlaneHom A B} (η : F ⟶ G) (θ : G ⟶ H) {p q : Q} (g : p ≤ q)
    {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g) :
    Icon.cellApp (η ≫ θ) g h X = Icon.cellApp η g h X ≫ Icon.cellApp θ g h X := rfl

/-- The icon of a column, as a functor. -/
def colFunctor (i j : P) (h : i ≤ j) :
    PlaneHom A B ⥤ CollageHom (A.col i j h) (B.col i j h) where
  obj F := F.col i j h
  map η :=
    { app := fun p q g ↦ (η.app p q g).app i j h
      μ_comm := fun g g' X Y ↦ (η.vμ_comm g g' h X Y).trans (Category.assoc _ _ _)
      ε_comm := fun p ↦ η.vε_comm p h }

/-- Horizontal composition of icons. -/
def hcomp {F F' : PlaneHom A B} {G G' : PlaneHom B C} (η : F ⟶ F') (θ : G ⟶ G') :
    F.comp G ⟶ F'.comp G' where
  app p q g := CollageHom.hcomp (η.app p q g) (θ.app p q g)
  vμ_comm {p q r} g g' {i j} h X Y := by
    change ((G.vμ g g' h _ _).hom ≫ (G.box (g.trans g') h).map _) ≫
        ((θ.app p r _).app i j h).app _ ≫ (G'.box (g.trans g') h).map _ =
      (C.vprod g g').map h (_ ≫ (G'.box g h).map _) (_ ≫ (G'.box g' h).map _) ≫
        (G'.vμ g g' h _ _).hom ≫ (G'.box (g.trans g') h).map _
    rw [← CollageProduct.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% (G'.vμ_naturality g g' h _ _),
      ← reassoc_of% (θ.vμ_comm g g' h _ _), ← Functor.map_comp, ← η.vμ_comm, Functor.map_comp,
      ← NatTrans.naturality_assoc]
  vε_comm p {i j} h := by
    change ((G.vε p h).hom ≫ (G.box le_rfl h).map _) ≫
        ((θ.app p p le_rfl).app i j h).app _ ≫ (G'.box le_rfl h).map _ =
      (G'.vε p h).hom ≫ (G'.box le_rfl h).map _
    rw [Category.assoc, NatTrans.naturality_assoc, reassoc_of% (θ.vε_comm p h),
      ← Functor.map_comp, η.vε_comm]

/-- The component of a horizontal composite. -/
theorem cellApp_hcomp {F F' : PlaneHom A B} {G G' : PlaneHom B C} (η : F ⟶ F') (θ : G ⟶ G')
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g) :
    Icon.cellApp (hcomp η θ) g h X =
      Icon.cellApp θ g h ((F.box g h).obj X) ≫ (G'.box g h).map (Icon.cellApp η g h X) := rfl

/-- The horizontal composite of identity icons is an identity. -/
theorem hcomp_id (F : PlaneHom A B) (G : PlaneHom B C) : hcomp (𝟙 F) (𝟙 G) = 𝟙 (F.comp G) :=
  hom_ext_cell fun g i j h X ↦ by
    rw [cellApp_hcomp, cellApp_id, cellApp_id, cellApp_id]
    exact (congrArg (𝟙 _ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- Horizontal composition of icons respects composition. -/
theorem hcomp_comp {F F' F'' : PlaneHom A B} {G G' G'' : PlaneHom B C} (η : F ⟶ F')
    (η' : F' ⟶ F'') (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    hcomp η θ ≫ hcomp η' θ' = hcomp (η ≫ η') (θ ≫ θ') :=
  hom_ext_cell fun g i j h X ↦ by
    change (_ ≫ (G'.box g h).map _) ≫ _ ≫ (G''.box g h).map _ =
      (_ ≫ _) ≫ (G''.box g h).map (_ ≫ _)
    have n := ((θ'.app _ _ g).app i j h).naturality (Icon.cellApp η g h X)
    erw [Functor.map_comp, Category.assoc, reassoc_of% n, Category.assoc]

/-- Horizontal composition of isomorphisms. -/
@[simps hom]
def hcompIso {F F' : PlaneHom A B} {G G' : PlaneHom B C} (η : F ≅ F') (θ : G ≅ G') :
    F.comp G ≅ F'.comp G' where
  hom := hcomp η.hom θ.hom
  inv := hcomp η.inv θ.inv
  hom_inv_id := by rw [hcomp_comp, η.hom_inv_id, θ.hom_inv_id, hcomp_id]
  inv_hom_id := by rw [hcomp_comp, η.inv_hom_id, θ.inv_hom_id, hcomp_id]

/-- An icon whose icons on rows are isomorphisms, as an isomorphism. -/
def isoMk {F G : PlaneHom A B} (η : F ⟶ G) (w : ∀ p q g, IsIso (η.app p q g)) : F ≅ G where
  hom := η
  inv :=
    { app := fun p q g ↦ have := w p q g; inv (η.app p q g)
      vμ_comm := fun {p q r} g g' {i j} h X Y ↦ by
        have hi : ∀ {p q : Q} (g : p ≤ q) (Z : A.Cell i j h p q g),
            Icon.cellApp η g h Z ≫
                (have := w p q g; (inv (η.app p q g)).app i j h).app Z = 𝟙 _ ∧
              (have := w p q g; (inv (η.app p q g)).app i j h).app Z ≫
                Icon.cellApp η g h Z = 𝟙 _ :=
          fun {p q} g Z ↦ by
            have := w p q g
            exact ⟨congrArg (fun a ↦ (CollageHom.Icon.app a i j h).app Z)
                (IsIso.hom_inv_id (η.app p q g)),
              congrArg (fun a ↦ (CollageHom.Icon.app a i j h).app Z)
                (IsIso.inv_hom_id (η.app p q g))⟩
        have : IsIso (Icon.cellApp η (g.trans g') h (A.vmul g g' h X Y)) :=
          ⟨_, (hi _ _).1, (hi _ _).2⟩
        rw [← cancel_mono (Icon.cellApp η (g.trans g') h (A.vmul g g' h X Y)), Category.assoc,
          (hi _ _).2, Category.comp_id, Category.assoc, η.vμ_comm g g' h X Y,
          CollageProduct.map_comp_assoc, (hi g X).2, (hi g' Y).2, CollageProduct.map_id,
          Category.id_comp]
      vε_comm := fun p {i j} h ↦ by
        have := w p p le_rfl
        rw [← η.vε_comm p h, Category.assoc]
        exact (congrArg ((F.vε p h).hom ≫ ·)
          (congrArg (fun a ↦ (CollageHom.Icon.app a i j h).app ((A.vpoint p).cell i j h))
            (IsIso.hom_inv_id (η.app p p le_rfl)))).trans (Category.comp_id _) }
  hom_inv_id := hom_ext fun p q g ↦ have := w p q g; IsIso.hom_inv_id (η.app p q g)
  inv_hom_id := hom_ext fun p q g ↦ have := w p q g; IsIso.inv_hom_id (η.app p q g)

/-- An invertible icon has invertible components. -/
theorem isIso_cellApp {F G : PlaneHom A B} (η : F ⟶ G) [IsIso η] {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j) (X : A.Cell i j h p q g) : IsIso (Icon.cellApp η g h X) :=
  ⟨Icon.cellApp (inv η) g h X,
    congrArg (fun t : F ⟶ F ↦ Icon.cellApp t g h X) (IsIso.hom_inv_id η),
    congrArg (fun t : G ⟶ G ↦ Icon.cellApp t g h X) (IsIso.inv_hom_id η)⟩

/-- An icon with invertible components is invertible. -/
theorem isIso_of_isIso_cellApp {F G : PlaneHom A B} (η : F ⟶ G)
    (w : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g),
      IsIso (Icon.cellApp η g h X)) : IsIso η := by
  have : ∀ p q g i j h, IsIso ((η.app p q g).app i j h) := fun p q g i j h ↦
    have : ∀ X, IsIso (((η.app p q g).app i j h).app X) := fun X ↦ w g h X
    NatIso.isIso_of_isIso_app _
  exact (isoMk η fun p q g ↦ (CollageHom.isoMk (η.app p q g)
    (fun i j h ↦ inv ((η.app p q g).app i j h)) (fun _ _ _ ↦ IsIso.hom_inv_id _)
    fun _ _ _ ↦ IsIso.inv_hom_id _).isIso_hom).isIso_hom

/-- The components of an icon at the boxes degenerate in `P` or in `Q` are isomorphisms. -/
structure IsIsoDiag {F G : PlaneHom A B} (η : F ⟶ G) : Prop where
  /-- On boxes degenerate in `P`. -/
  row : ∀ {p q : Q} (g : p ≤ q) (i : P) (X : A.Cell i i le_rfl p q g),
    IsIso (Icon.cellApp η g le_rfl X)
  /-- On boxes degenerate in `Q`. -/
  col : ∀ (p : Q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p p le_rfl),
    IsIso (Icon.cellApp η le_rfl h X)

/-- An invertible icon is invertible on degenerate boxes. -/
theorem isIsoDiag_of_isIso {F G : PlaneHom A B} (η : F ⟶ G) [IsIso η] : IsIsoDiag η where
  row g _ X := isIso_cellApp η g le_rfl X
  col _ _ _ h X := isIso_cellApp η le_rfl h X

/-- Identities are invertible on degenerate boxes. -/
theorem isIsoDiag_id (F : PlaneHom A B) : IsIsoDiag (𝟙 F) :=
  isIsoDiag_of_isIso _

/-- Invertibility on degenerate boxes is closed under composition of icons. -/
theorem IsIsoDiag.comp {F G H : PlaneHom A B} {η : F ⟶ G} {θ : G ⟶ H} (hη : IsIsoDiag η)
    (hθ : IsIsoDiag θ) : IsIsoDiag (η ≫ θ) where
  row g i X :=
    have := hη.row g i X
    have := hθ.row g i X
    inferInstanceAs (IsIso (Icon.cellApp η g le_rfl X ≫ Icon.cellApp θ g le_rfl X))
  col p _ _ h X :=
    have := hη.col p h X
    have := hθ.col p h X
    inferInstanceAs (IsIso (Icon.cellApp η le_rfl h X ≫ Icon.cellApp θ le_rfl h X))

/-- Invertibility on degenerate boxes is closed under horizontal composition. -/
theorem IsIsoDiag.hcomp {F F' : PlaneHom A B} {G G' : PlaneHom B C} {η : F ⟶ F'} {θ : G ⟶ G'}
    (hη : IsIsoDiag η) (hθ : IsIsoDiag θ) : IsIsoDiag (PlaneHom.hcomp η θ) where
  row g i X :=
    have := hη.row g i X
    have := hθ.row g i ((F.box g le_rfl).obj X)
    inferInstanceAs (IsIso (Icon.cellApp θ g le_rfl ((F.box g le_rfl).obj X) ≫
      (G'.box g le_rfl).map (Icon.cellApp η g le_rfl X)))
  col p _ _ h X :=
    have := hη.col p h X
    have := hθ.col p h ((F.box le_rfl h).obj X)
    inferInstanceAs (IsIso (Icon.cellApp θ le_rfl h ((F.box le_rfl h).obj X) ≫
      (G'.box le_rfl h).map (Icon.cellApp η le_rfl h X)))

/-- Restriction of icons, as a functor. -/
def restrictFunctor (f : P' →o P) (e : Q' →o Q) :
    PlaneHom A B ⥤ PlaneHom (A.restrict f e) (B.restrict f e) where
  obj F := F.restrict f e
  map η :=
    { app := fun p q g ↦
        (CollageHom.restrictFunctor f).map (η.app (e p) (e q) (e.monotone g))
      vμ_comm := fun {_ _ _} g g' {_ _} h ↦
        η.vμ_comm (e.monotone g) (e.monotone g') (f.monotone h)
      vε_comm := fun p {_ _} h ↦ η.vε_comm (e p) (f.monotone h) }

/-- Invertibility on degenerate boxes is stable under restriction. -/
theorem IsIsoDiag.restrict {F G : PlaneHom A B} {η : F ⟶ G} (hη : IsIsoDiag η)
    (f : P' →o P) (e : Q' →o Q) : IsIsoDiag ((restrictFunctor f e).map η) where
  row g i X := hη.row (e.monotone g) (f i) X
  col p _ _ h X := hη.col (e p) (f.monotone h) X

/-- An isomorphism of morphisms of planes as an isomorphism of functors on a box. -/
def boxIso {F G : PlaneHom A B} (η : F ≅ G) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) :
    F.box g h ≅ G.box g h where
  hom := (η.hom.app p q g).app i j h
  inv := (η.inv.app p q g).app i j h
  hom_inv_id := congrArg (fun t : F ⟶ F ↦ (t.app p q g).app i j h) η.hom_inv_id
  inv_hom_id := congrArg (fun t : G ⟶ G ↦ (t.app p q g).app i j h) η.inv_hom_id

end PlaneHom

end BraidedDualizability.BrTensModel

end
