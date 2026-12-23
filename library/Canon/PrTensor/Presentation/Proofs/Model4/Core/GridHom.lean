import Canon.PrTensor.Presentation.Proofs.Model.LevelStringOps
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridData
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHomUnitors

/-!
# Morphisms of grids and icons between them

A morphism of grids is a morphism of planes at every subset with comparisons of products and of
unit cells; on every row and on every column it is a morphism of level diagrams. An icon is a
family of icons of morphisms of planes commuting with the comparisons.

## Main definitions

* `BraidedDualizability.BrTensModel.GridHom`: morphisms of grids.
* `BraidedDualizability.BrTensModel.GridHom.row`, `GridHom.col`: the morphisms of a row and of a
  column.
* `BraidedDualizability.BrTensModel.GridHom.Icon`: icons.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m m' m'' : ℕ} {P Q P' Q' P'' Q'' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] [Preorder P''] [Preorder Q'']

set_option genSizeOf false in
set_option genInjectivity false in
/-- A morphism of grids: morphisms of planes at the subsets with comparisons of products and of
unit cells which respect both compositions, both families of units and the constraints. -/
structure GridHom (L L' : GridData k m P Q) where
  /-- The morphism of planes at a subset. -/
  hom : ∀ S : Fin m → Bool, PlaneHom (L.plane S) (L'.plane S)
  /-- The comparison of products. -/
  ν : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : (L.plane T).Cell i j h p q g) (Y : (L.plane U).Cell i j h p q g),
    L'.times s g h (((hom T).box g h).obj X) (((hom U).box g h).obj Y) ≅
      ((hom W).box g h).obj (L.times s g h X Y)
  /-- The comparison of unit cells. -/
  oneIso : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j),
    (L'.one hS).cell i j h p q g ≅ ((hom S).box g h).obj ((L.one hS).cell i j h p q g)
  /-- The comparison of products is natural. -/
  ν_naturality : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j) {X X' : (L.plane T).Cell i j h p q g} (f : X ⟶ X')
    {Y Y' : (L.plane U).Cell i j h p q g} (f' : Y ⟶ Y'),
    (L'.prod s).map g h (((hom T).box g h).map f) (((hom U).box g h).map f') ≫
        (ν s g h X' Y').hom =
      (ν s g h X Y).hom ≫ ((hom W).box g h).map ((L.prod s).map g h f f')
  /-- The comparison of products commutes with composition along `P`. -/
  ν_comp : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {p q : Q} (g : p ≤ q) {i j l : P}
    (h : i ≤ j) (h' : j ≤ l)
    (X : (L.plane T).Cell i j h p q g) (Y : (L.plane U).Cell i j h p q g)
    (X' : (L.plane T).Cell j l h' p q g) (Y' : (L.plane U).Cell j l h' p q g),
    (((L'.prod s).row p q g).interchange h h' _ _ _ _).hom ≫
        (L'.prod s).map g (h.trans h') (((hom T).row p q g).μ h h' X X').hom
          (((hom U).row p q g).μ h h' Y Y').hom ≫ (ν s g (h.trans h') _ _).hom =
      ((L'.plane W).row p q g).mulHom h h' (ν s g h X Y).hom (ν s g h' X' Y').hom ≫
        (((hom W).row p q g).μ h h' _ _).hom ≫
          ((hom W).box g (h.trans h')).map (((L.prod s).row p q g).interchange h h' X Y X' Y').hom
  /-- The comparison of products respects units along `P`. -/
  ν_unit : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {p q : Q} (g : p ≤ q) (i : P),
    (((L'.prod s).row p q g).unitIso i).hom ≫
        (L'.prod s).map g le_rfl (((hom T).row p q g).ε i).hom (((hom U).row p q g).ε i).hom ≫
          (ν s g le_rfl _ _).hom =
      (((hom W).row p q g).ε i).hom ≫
        ((hom W).box g le_rfl).map (((L.prod s).row p q g).unitIso i).hom
  /-- The comparison of products commutes with composition along `Q`. -/
  ν_vcomp : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)
    {i j : P} (h : i ≤ j)
    (X : (L.plane T).Cell i j h p q g) (Y : (L.plane U).Cell i j h p q g)
    (X' : (L.plane T).Cell i j h q r g') (Y' : (L.plane U).Cell i j h q r g'),
    ((L'.prod s).vinterchange g g' h _ _ _ _).hom ≫
        (L'.prod s).map (g.trans g') h ((hom T).vμ g g' h X X').hom
          ((hom U).vμ g g' h Y Y').hom ≫ (ν s (g.trans g') h _ _).hom =
      ((L'.plane W).vprod g g').map h (ν s g h X Y).hom (ν s g' h X' Y').hom ≫
        ((hom W).vμ g g' h _ _).hom ≫
          ((hom W).box (g.trans g') h).map ((L.prod s).vinterchange g g' h X Y X' Y').hom
  /-- The comparison of products respects units along `Q`. -/
  ν_vunit : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) (p : Q) {i j : P} (h : i ≤ j),
    ((L'.prod s).vunitIso p h).hom ≫
        (L'.prod s).map le_rfl h ((hom T).vε p h).hom ((hom U).vε p h).hom ≫
          (ν s le_rfl h _ _).hom =
      ((hom W).vε p h).hom ≫ ((hom W).box le_rfl h).map ((L.prod s).vunitIso p h).hom
  /-- The comparison of unit cells commutes with composition along `P`. -/
  oneIso_comp : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {p q : Q} (g : p ≤ q) {i j l : P}
    (h : i ≤ j) (h' : j ≤ l),
    (((L'.one hS).row p q g).compIso h h').hom ≫ (oneIso hS g (h.trans h')).hom =
      ((L'.plane S).row p q g).mulHom h h' (oneIso hS g h).hom (oneIso hS g h').hom ≫
        (((hom S).row p q g).μ h h' _ _).hom ≫
          ((hom S).box g (h.trans h')).map (((L.one hS).row p q g).compIso h h').hom
  /-- The comparison of unit cells respects units along `P`. -/
  oneIso_unit : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {p q : Q} (g : p ≤ q) (i : P),
    (((L'.one hS).row p q g).unitIso i).hom ≫ (oneIso hS g le_rfl).hom =
      (((hom S).row p q g).ε i).hom ≫
        ((hom S).box g le_rfl).map (((L.one hS).row p q g).unitIso i).hom
  /-- The comparison of unit cells commutes with composition along `Q`. -/
  oneIso_vcomp : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)
    {i j : P} (h : i ≤ j),
    ((L'.one hS).vcompIso g g' h).hom ≫ (oneIso hS (g.trans g') h).hom =
      ((L'.plane S).vprod g g').map h (oneIso hS g h).hom (oneIso hS g' h).hom ≫
        ((hom S).vμ g g' h _ _).hom ≫
          ((hom S).box (g.trans g') h).map ((L.one hS).vcompIso g g' h).hom
  /-- The comparison of unit cells respects units along `Q`. -/
  oneIso_vunit : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) (p : Q) {i j : P} (h : i ≤ j),
    ((L'.one hS).vunitIso p h).hom ≫ (oneIso hS le_rfl h).hom =
      ((hom S).vε p h).hom ≫ ((hom S).box le_rfl h).map ((L.one hS).vunitIso p h).hom
  /-- The comparisons respect associativity. -/
  ν_α : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W)
    (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : (L.plane T).Cell i j h p q g) (Y : (L.plane U).Cell i j h p q g)
    (Z : (L.plane V).Cell i j h p q g),
    (L'.prod h₂).map g h (ν h₁ g h X Y).hom (𝟙 _) ≫ (ν h₂ g h _ Z).hom ≫
        ((hom W).box g h).map (L.α h₁ h₂ h₃ h₄ g h X Y Z).hom =
      (L'.α h₁ h₂ h₃ h₄ g h _ _ _).hom ≫ (L'.prod h₄).map g h (𝟙 _) (ν h₃ g h Y Z).hom ≫
        (ν h₄ g h X _).hom
  /-- The comparisons respect symmetry. -/
  ν_σ : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W) {p q : Q}
    (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (L.plane T).Cell i j h p q g)
    (Y : (L.plane U).Cell i j h p q g),
    (ν h₁ g h X Y).hom ≫ ((hom W).box g h).map (L.σ h₁ h₂ g h X Y).hom =
      (L'.σ h₁ h₂ g h _ _).hom ≫ (ν h₂ g h Y X).hom
  /-- The comparisons respect units. -/
  ν_υ : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S) {p q : Q}
    (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (L.plane S).Cell i j h p q g),
    (L'.prod h₁).map g h (oneIso hE g h).hom (𝟙 _) ≫ (ν h₁ g h _ X).hom ≫
        ((hom S).box g h).map (L.υ hE h₁ g h X).hom =
      (L'.υ hE h₁ g h _).hom

namespace GridHom

variable {L L' L'' : GridData k m P Q}

/-- The morphism of level diagrams on a row. -/
def row (F : GridHom L L') (p q : Q) (g : p ≤ q) : LevelHom (L.level p q g) (L'.level p q g) where
  hom S := (F.hom S).row p q g
  ν s _ _ h := F.ν s g h
  oneIso hS _ _ h := F.oneIso hS g h
  ν_naturality s _ _ h := F.ν_naturality s g h
  ν_comp s := F.ν_comp s g
  ν_unit s := F.ν_unit s g
  oneIso_comp hS := F.oneIso_comp hS g
  oneIso_unit hS := F.oneIso_unit hS g
  ν_α h₁ h₂ h₃ h₄ := F.ν_α h₁ h₂ h₃ h₄ g
  ν_σ h₁ h₂ := F.ν_σ h₁ h₂ g
  ν_υ hE h₁ := F.ν_υ hE h₁ g

/-- The morphism of level diagrams on a column. -/
def col (F : GridHom L L') (i j : P) (h : i ≤ j) :
    LevelHom (L.colLevel i j h) (L'.colLevel i j h) where
  hom S := (F.hom S).col i j h
  ν s _ _ g := F.ν s g h
  oneIso hS _ _ g := F.oneIso hS g h
  ν_naturality s _ _ g := F.ν_naturality s g h
  ν_comp s _ _ _ g g' := F.ν_vcomp s g g' h
  ν_unit s p := F.ν_vunit s p h
  oneIso_comp hS _ _ _ g g' := F.oneIso_vcomp hS g g' h
  oneIso_unit hS p := F.oneIso_vunit hS p h
  ν_α h₁ h₂ h₃ h₄ _ _ g := F.ν_α h₁ h₂ h₃ h₄ g h
  ν_σ h₁ h₂ _ _ g := F.ν_σ h₁ h₂ g h
  ν_υ hE h₁ _ _ g := F.ν_υ hE h₁ g h

variable (L) in
/-- The identity morphism. -/
protected def id : GridHom L L where
  hom S := PlaneHom.id (L.plane S)
  ν {_ _ _} _ {_ _} _ {_ _} _ _ _ := Iso.refl _
  oneIso {_} _ {_ _} _ {_ _} _ := Iso.refl _
  ν_naturality {_ _ _} s {p q} g {_ _} h :=
    (LevelHom.id (L.level p q g)).ν_naturality s h
  ν_comp {_ _ _} s {p q} g := (LevelHom.id (L.level p q g)).ν_comp s
  ν_unit {_ _ _} s {p q} g := (LevelHom.id (L.level p q g)).ν_unit s
  ν_vcomp {_ _ _} s {_ _ _} g g' {i j} h := (LevelHom.id (L.colLevel i j h)).ν_comp s g g'
  ν_vunit {_ _ _} s p {i j} h := (LevelHom.id (L.colLevel i j h)).ν_unit s p
  oneIso_comp {_} hS {p q} g := (LevelHom.id (L.level p q g)).oneIso_comp hS
  oneIso_unit {_} hS {p q} g := (LevelHom.id (L.level p q g)).oneIso_unit hS
  oneIso_vcomp {_} hS {_ _ _} g g' {i j} h :=
    (LevelHom.id (L.colLevel i j h)).oneIso_comp hS g g'
  oneIso_vunit {_} hS p {i j} h := (LevelHom.id (L.colLevel i j h)).oneIso_unit hS p
  ν_α {_ _ _ _ _ _} h₁ h₂ h₃ h₄ {p q} g := (LevelHom.id (L.level p q g)).ν_α h₁ h₂ h₃ h₄
  ν_σ {_ _ _} h₁ h₂ {p q} g := (LevelHom.id (L.level p q g)).ν_σ h₁ h₂
  ν_υ {_ _} hE h₁ {p q} g := (LevelHom.id (L.level p q g)).ν_υ hE h₁

/-- The composite of two morphisms, the first applied first. -/
def comp (F : GridHom L L') (G : GridHom L' L'') : GridHom L L'' where
  hom S := (F.hom S).comp (G.hom S)
  ν {_ _ _} s {p q} g {_ _} h X Y := ((F.row p q g).comp (G.row p q g)).ν s h X Y
  oneIso {_} hS {p q} g {_ _} h := ((F.row p q g).comp (G.row p q g)).oneIso hS h
  ν_naturality {_ _ _} s {p q} g {_ _} h :=
    ((F.row p q g).comp (G.row p q g)).ν_naturality s h
  ν_comp {_ _ _} s {p q} g := ((F.row p q g).comp (G.row p q g)).ν_comp s
  ν_unit {_ _ _} s {p q} g := ((F.row p q g).comp (G.row p q g)).ν_unit s
  ν_vcomp {_ _ _} s {_ _ _} g g' {i j} h :=
    ((F.col i j h).comp (G.col i j h)).ν_comp s g g'
  ν_vunit {_ _ _} s p {i j} h := ((F.col i j h).comp (G.col i j h)).ν_unit s p
  oneIso_comp {_} hS {p q} g := ((F.row p q g).comp (G.row p q g)).oneIso_comp hS
  oneIso_unit {_} hS {p q} g := ((F.row p q g).comp (G.row p q g)).oneIso_unit hS
  oneIso_vcomp {_} hS {_ _ _} g g' {i j} h :=
    ((F.col i j h).comp (G.col i j h)).oneIso_comp hS g g'
  oneIso_vunit {_} hS p {i j} h := ((F.col i j h).comp (G.col i j h)).oneIso_unit hS p
  ν_α {_ _ _ _ _ _} h₁ h₂ h₃ h₄ {p q} g :=
    ((F.row p q g).comp (G.row p q g)).ν_α h₁ h₂ h₃ h₄
  ν_σ {_ _ _} h₁ h₂ {p q} g := ((F.row p q g).comp (G.row p q g)).ν_σ h₁ h₂
  ν_υ {_ _} hE h₁ {p q} g := ((F.row p q g).comp (G.row p q g)).ν_υ hE h₁

/-- Restriction along a map of subsets and monotone maps of both preorders. -/
def pullback (F : GridHom L L') (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) :
    GridHom (L.pullback φ f e) (L'.pullback φ f e) where
  hom S := (F.hom (φ.toFun S)).restrict f e
  ν {_ _ _} s {_ _} g {_ _} h := F.ν (φ.map_sum s) (e.monotone g) (f.monotone h)
  oneIso {_} hS {_ _} g {_ _} h := F.oneIso (φ.map_empty hS) (e.monotone g) (f.monotone h)
  ν_naturality {_ _ _} s {_ _} g {_ _} h :=
    F.ν_naturality (φ.map_sum s) (e.monotone g) (f.monotone h)
  ν_comp {_ _ _} s {_ _} g {_ _ _} h h' :=
    F.ν_comp (φ.map_sum s) (e.monotone g) (f.monotone h) (f.monotone h')
  ν_unit {_ _ _} s {_ _} g i := F.ν_unit (φ.map_sum s) (e.monotone g) (f i)
  ν_vcomp {_ _ _} s {_ _ _} g g' {_ _} h :=
    F.ν_vcomp (φ.map_sum s) (e.monotone g) (e.monotone g') (f.monotone h)
  ν_vunit {_ _ _} s p {_ _} h := F.ν_vunit (φ.map_sum s) (e p) (f.monotone h)
  oneIso_comp {_} hS {_ _} g {_ _ _} h h' :=
    F.oneIso_comp (φ.map_empty hS) (e.monotone g) (f.monotone h) (f.monotone h')
  oneIso_unit {_} hS {_ _} g i := F.oneIso_unit (φ.map_empty hS) (e.monotone g) (f i)
  oneIso_vcomp {_} hS {_ _ _} g g' {_ _} h :=
    F.oneIso_vcomp (φ.map_empty hS) (e.monotone g) (e.monotone g') (f.monotone h)
  oneIso_vunit {_} hS p {_ _} h := F.oneIso_vunit (φ.map_empty hS) (e p) (f.monotone h)
  ν_α {_ _ _ _ _ _} h₁ h₂ h₃ h₄ {_ _} g {_ _} h :=
    F.ν_α (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃) (φ.map_sum h₄) (e.monotone g)
      (f.monotone h)
  ν_σ {_ _ _} h₁ h₂ {_ _} g {_ _} h :=
    F.ν_σ (φ.map_sum h₁) (φ.map_sum h₂) (e.monotone g) (f.monotone h)
  ν_υ {_ _} hE h₁ {_ _} g {_ _} h :=
    F.ν_υ (φ.map_empty hE) (φ.map_sum h₁) (e.monotone g) (f.monotone h)

/-- An icon between morphisms of grids. -/
@[ext]
structure Icon (F G : GridHom L L') where
  /-- The icon at a subset. -/
  app : ∀ S, F.hom S ⟶ G.hom S
  /-- It commutes with the comparisons of products. -/
  ν_comm : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j) (X : (L.plane T).Cell i j h p q g) (Y : (L.plane U).Cell i j h p q g),
    (F.ν s g h X Y).hom ≫ PlaneHom.Icon.cellApp (app W) g h (L.times s g h X Y) =
      (L'.prod s).map g h (PlaneHom.Icon.cellApp (app T) g h X)
        (PlaneHom.Icon.cellApp (app U) g h Y) ≫ (G.ν s g h X Y).hom
  /-- It commutes with the comparisons of unit cells. -/
  oneIso_comm : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j),
    (F.oneIso hS g h).hom ≫ PlaneHom.Icon.cellApp (app S) g h ((L.one hS).cell i j h p q g) =
      (G.oneIso hS g h).hom

/-- The icon of level diagrams on a row. -/
def Icon.row {F G : GridHom L L'} (η : Icon F G) (p q : Q) (g : p ≤ q) :
    F.row p q g ⟶ G.row p q g where
  app S := (η.app S).app p q g
  ν_comm {_ _ _} s {_ _} h := η.ν_comm s g h
  oneIso_comm {_} hS {_ _} h := η.oneIso_comm hS g h

/-- The identity icon of a morphism of grids. -/
def Icon.id (F : GridHom L L') : Icon F F :=
  { app := fun S ↦ 𝟙 (F.hom S)
    ν_comm := fun {_ _ _} s {p q} g {_ _} h X Y ↦
      LevelHom.Icon.ν_comm (𝟙 (F.row p q g)) s h X Y
    oneIso_comm := fun {_} hS {p q} g {_ _} h ↦
      LevelHom.Icon.oneIso_comm (𝟙 (F.row p q g)) hS h }

/-- The composite of two icons between morphisms of grids. -/
def Icon.comp {F G H : GridHom L L'} (η : Icon F G) (θ : Icon G H) : Icon F H :=
  { app := fun S ↦ η.app S ≫ θ.app S
    ν_comm := fun {_ _ _} s {p q} g {_ _} h X Y ↦
      LevelHom.Icon.ν_comm (η.row p q g ≫ θ.row p q g) s h X Y
    oneIso_comm := fun {_} hS {p q} g {_ _} h ↦
      LevelHom.Icon.oneIso_comm (η.row p q g ≫ θ.row p q g) hS h }

/-- Morphisms of grids and icons form a category. -/
instance category : Category (GridHom L L') where
  Hom := Icon
  id := Icon.id
  comp := Icon.comp
  id_comp η := Icon.ext (funext fun S ↦ Category.id_comp (η.app S))
  comp_id η := Icon.ext (funext fun S ↦ Category.comp_id (η.app S))
  assoc η θ ζ := Icon.ext (funext fun S ↦ Category.assoc (η.app S) (θ.app S) (ζ.app S))

/-- Icons are equal if their icons at the subsets are. -/
@[ext]
theorem hom_ext {F G : GridHom L L'} {η θ : F ⟶ G} (w : ∀ S, η.app S = θ.app S) : η = θ :=
  Icon.ext (funext w)

/-- The component of an icon at a cell. -/
abbrev Icon.cellApp {F G : GridHom L L'} (η : F ⟶ G) (S : Fin m → Bool) {p q : Q} (g : p ≤ q)
    {i j : P} (h : i ≤ j) (X : (L.plane S).Cell i j h p q g) :
    ((F.hom S).box g h).obj X ⟶ ((G.hom S).box g h).obj X :=
  PlaneHom.Icon.cellApp (η.app S) g h X

/-- Icons are equal if their components at all cells are. -/
theorem hom_ext_cell {F G : GridHom L L'} {η θ : F ⟶ G}
    (w : ∀ (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
      (X : (L.plane S).Cell i j h p q g), Icon.cellApp η S g h X = Icon.cellApp θ S g h X) :
    η = θ :=
  hom_ext fun S ↦ PlaneHom.hom_ext_cell (w S)

/-- Horizontal composition of icons. -/
def hcomp {F F' : GridHom L L'} {G G' : GridHom L' L''} (η : F ⟶ F') (θ : G ⟶ G') :
    F.comp G ⟶ F'.comp G' where
  app S := PlaneHom.hcomp (η.app S) (θ.app S)
  ν_comm {_ _ _} s {p q} g {_ _} h X Y :=
    LevelHom.Icon.ν_comm (LevelHom.hcomp (η.row p q g) (θ.row p q g)) s h X Y
  oneIso_comm {_} hS {p q} g {_ _} h :=
    LevelHom.Icon.oneIso_comm (LevelHom.hcomp (η.row p q g) (θ.row p q g)) hS h

/-- An icon whose icons at the subsets are isomorphisms, as an isomorphism. -/
def isoMk {F G : GridHom L L'} (η : F ⟶ G) (w : ∀ S, IsIso (η.app S)) : F ≅ G where
  hom := η
  inv :=
    { app := fun S ↦ have := w S; inv (η.app S)
      ν_comm := fun {T U W} s {p q} g {i j} h X Y ↦ by
        have := w T
        have := w U
        have := w W
        have := PlaneHom.isIso_cellApp (η.app W) g h (L.times s g h X Y)
        have e : ∀ (S : Fin m → Bool) [IsIso (η.app S)] (Z : (L.plane S).Cell i j h p q g),
            PlaneHom.Icon.cellApp (inv (η.app S)) g h Z ≫
              PlaneHom.Icon.cellApp (η.app S) g h Z = 𝟙 _ := fun S _ Z ↦
          congrArg (fun t ↦ PlaneHom.Icon.cellApp t g h Z) (IsIso.inv_hom_id (η.app S))
        rw [← cancel_mono (PlaneHom.Icon.cellApp (η.app W) g h (L.times s g h X Y)),
          Category.assoc, e W, Category.comp_id, Category.assoc, η.ν_comm s g h X Y,
          CollageProduct.map_comp_assoc, e T X, e U Y, CollageProduct.map_id, Category.id_comp]
      oneIso_comm := fun {S} hS {p q} g {i j} h ↦ by
        have := w S
        rw [← η.oneIso_comm hS g h, Category.assoc]
        exact (congrArg ((F.oneIso hS g h).hom ≫ ·)
          (congrArg (fun t ↦ PlaneHom.Icon.cellApp t g h ((L.one hS).cell i j h p q g))
            (IsIso.hom_inv_id (η.app S)))).trans (Category.comp_id _) }
  hom_inv_id := hom_ext fun S ↦ have := w S; IsIso.hom_inv_id (η.app S)
  inv_hom_id := hom_ext fun S ↦ have := w S; IsIso.inv_hom_id (η.app S)

/-- The functor of a morphism of grids on a box. -/
abbrev box (F : GridHom L L') (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) :
    (L.plane S).Cell i j h p q g ⥤ (L'.plane S).Cell i j h p q g :=
  (F.hom S).box g h

/-- The icon of level diagrams on a column. -/
def Icon.col {F G : GridHom L L'} (η : Icon F G) (i j : P) (h : i ≤ j) :
    F.col i j h ⟶ G.col i j h where
  app S := (PlaneHom.colFunctor i j h).map (η.app S)
  ν_comm {_ _ _} s {_ _} g := η.ν_comm s g h
  oneIso_comm {_} hS {_ _} g := η.oneIso_comm hS g h

/-- The component of a horizontal composite. -/
theorem cellApp_hcomp {F F' : GridHom L L'} {G G' : GridHom L' L''} (η : F ⟶ F') (θ : G ⟶ G')
    (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : (L.plane S).Cell i j h p q g) :
    Icon.cellApp (hcomp η θ) S g h X = Icon.cellApp θ S g h ((F.box S g h).obj X) ≫
      (G'.box S g h).map (Icon.cellApp η S g h X) := rfl

/-- The horizontal composite of identity icons is an identity. -/
theorem hcomp_id (F : GridHom L L') (G : GridHom L' L'') : hcomp (𝟙 F) (𝟙 G) = 𝟙 (F.comp G) :=
  hom_ext fun S ↦ PlaneHom.hcomp_id (F.hom S) (G.hom S)

/-- Horizontal composition of icons respects composition. -/
theorem hcomp_comp {F F' F'' : GridHom L L'} {G G' G'' : GridHom L' L''} (η : F ⟶ F')
    (η' : F' ⟶ F'') (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    hcomp η θ ≫ hcomp η' θ' = hcomp (η ≫ η') (θ ≫ θ') :=
  hom_ext fun S ↦ PlaneHom.hcomp_comp (η.app S) (η'.app S) (θ.app S) (θ'.app S)

/-- Horizontal composition of isomorphisms. -/
@[simps hom]
def hcompIso {F F' : GridHom L L'} {G G' : GridHom L' L''} (η : F ≅ F') (θ : G ≅ G') :
    F.comp G ≅ F'.comp G' where
  hom := hcomp η.hom θ.hom
  inv := hcomp η.inv θ.inv
  hom_inv_id := by rw [hcomp_comp, η.hom_inv_id, θ.hom_inv_id, hcomp_id]
  inv_hom_id := by rw [hcomp_comp, η.inv_hom_id, θ.inv_hom_id, hcomp_id]

/-- Composition of morphisms is associative, by an icon with identity components. -/
def assocIso {L₄ : GridData k m P Q} (F : GridHom L L') (G : GridHom L' L'')
    (H : GridHom L'' L₄) : (F.comp G).comp H ≅ F.comp (G.comp H) where
  hom :=
    { app := fun S ↦ (PlaneHom.assocIso (F.hom S) (G.hom S) (H.hom S)).hom
      ν_comm := fun {_ _ _} s {p q} g {_ _} h ↦
        (LevelHom.assocIso (F.row p q g) (G.row p q g) (H.row p q g)).hom.ν_comm s h
      oneIso_comm := fun {_} hS {p q} g {_ _} h ↦
        (LevelHom.assocIso (F.row p q g) (G.row p q g) (H.row p q g)).hom.oneIso_comm hS h }
  inv :=
    { app := fun S ↦ (PlaneHom.assocIso (F.hom S) (G.hom S) (H.hom S)).inv
      ν_comm := fun {_ _ _} s {p q} g {_ _} h ↦
        (LevelHom.assocIso (F.row p q g) (G.row p q g) (H.row p q g)).inv.ν_comm s h
      oneIso_comm := fun {_} hS {p q} g {_ _} h ↦
        (LevelHom.assocIso (F.row p q g) (G.row p q g) (H.row p q g)).inv.oneIso_comm hS h }
  hom_inv_id := hom_ext fun _ ↦ Iso.hom_inv_id _
  inv_hom_id := hom_ext fun _ ↦ Iso.inv_hom_id _

/-- The identity is a unit on the left, by an icon with identity components. -/
def idCompIso (F : GridHom L L') : (GridHom.id L).comp F ≅ F where
  hom :=
    { app := fun S ↦ (PlaneHom.idCompIso (F.hom S)).hom
      ν_comm := fun {_ _ _} s {p q} g {_ _} h ↦
        (LevelHom.idCompIso (F.row p q g)).hom.ν_comm s h
      oneIso_comm := fun {_} hS {p q} g {_ _} h ↦
        (LevelHom.idCompIso (F.row p q g)).hom.oneIso_comm hS h }
  inv :=
    { app := fun S ↦ (PlaneHom.idCompIso (F.hom S)).inv
      ν_comm := fun {_ _ _} s {p q} g {_ _} h ↦
        (LevelHom.idCompIso (F.row p q g)).inv.ν_comm s h
      oneIso_comm := fun {_} hS {p q} g {_ _} h ↦
        (LevelHom.idCompIso (F.row p q g)).inv.oneIso_comm hS h }
  hom_inv_id := hom_ext fun _ ↦ Iso.hom_inv_id _
  inv_hom_id := hom_ext fun _ ↦ Iso.inv_hom_id _

/-- The identity is a unit on the right, by an icon with identity components. -/
def compIdIso (F : GridHom L L') : F.comp (GridHom.id L') ≅ F where
  hom :=
    { app := fun S ↦ (PlaneHom.compIdIso (F.hom S)).hom
      ν_comm := fun {_ _ _} s {p q} g {_ _} h ↦
        (LevelHom.compIdIso (F.row p q g)).hom.ν_comm s h
      oneIso_comm := fun {_} hS {p q} g {_ _} h ↦
        (LevelHom.compIdIso (F.row p q g)).hom.oneIso_comm hS h }
  inv :=
    { app := fun S ↦ (PlaneHom.compIdIso (F.hom S)).inv
      ν_comm := fun {_ _ _} s {p q} g {_ _} h ↦
        (LevelHom.compIdIso (F.row p q g)).inv.ν_comm s h
      oneIso_comm := fun {_} hS {p q} g {_ _} h ↦
        (LevelHom.compIdIso (F.row p q g)).inv.oneIso_comm hS h }
  hom_inv_id := hom_ext fun _ ↦ Iso.hom_inv_id _
  inv_hom_id := hom_ext fun _ ↦ Iso.inv_hom_id _

/-- The components of an icon at the boxes degenerate in `P` or in `Q` are isomorphisms. -/
def IsIsoDiag {F G : GridHom L L'} (η : F ⟶ G) : Prop :=
  ∀ S, PlaneHom.IsIsoDiag (η.app S)

/-- An invertible icon is invertible on degenerate boxes. -/
theorem isIsoDiag_of_isIso {F G : GridHom L L'} (η : F ⟶ G) [IsIso η] : IsIsoDiag η := fun S ↦
  have : IsIso (η.app S) := ⟨(inv η).app S,
    congrArg (fun t : F ⟶ F ↦ t.app S) (IsIso.hom_inv_id η),
    congrArg (fun t : G ⟶ G ↦ t.app S) (IsIso.inv_hom_id η)⟩
  PlaneHom.isIsoDiag_of_isIso _

/-- Identities are invertible on degenerate boxes. -/
theorem isIsoDiag_id (F : GridHom L L') : IsIsoDiag (𝟙 F) :=
  isIsoDiag_of_isIso _

/-- Invertibility on degenerate boxes is closed under composition of icons. -/
theorem IsIsoDiag.comp {F G H : GridHom L L'} {η : F ⟶ G} {θ : G ⟶ H} (hη : IsIsoDiag η)
    (hθ : IsIsoDiag θ) : IsIsoDiag (η ≫ θ) :=
  fun S ↦ (hη S).comp (hθ S)

/-- Invertibility on degenerate boxes is closed under horizontal composition. -/
theorem IsIsoDiag.hcomp {F F' : GridHom L L'} {G G' : GridHom L' L''} {η : F ⟶ F'} {θ : G ⟶ G'}
    (hη : IsIsoDiag η) (hθ : IsIsoDiag θ) : IsIsoDiag (GridHom.hcomp η θ) :=
  fun S ↦ (hη S).hcomp (hθ S)

/-- Restriction of icons, as a functor. -/
def pullbackFunctor (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) :
    GridHom L L' ⥤ GridHom (L.pullback φ f e) (L'.pullback φ f e) where
  obj F := F.pullback φ f e
  map η :=
    { app := fun S ↦ (PlaneHom.restrictFunctor f e).map (η.app (φ.toFun S))
      ν_comm := fun {_ _ _} s {_ _} g {_ _} h ↦
        η.ν_comm (φ.map_sum s) (e.monotone g) (f.monotone h)
      oneIso_comm := fun {_} hS {_ _} g {_ _} h ↦
        η.oneIso_comm (φ.map_empty hS) (e.monotone g) (f.monotone h) }

/-- Invertibility on degenerate boxes is stable under restriction. -/
theorem IsIsoDiag.pullback {F G : GridHom L L'} {η : F ⟶ G} (hη : IsIsoDiag η)
    (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) :
    IsIsoDiag ((pullbackFunctor φ f e).map η) :=
  fun S ↦ (hη (φ.toFun S)).restrict f e

end GridHom

end BraidedDualizability.BrTensModel

end
