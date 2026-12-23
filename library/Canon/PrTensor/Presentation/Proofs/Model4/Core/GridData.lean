import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneProduct

/-!
# Grids: planes over the subsets of finitely many points

A grid on `m` points and two preorders has a plane for every subset of the points, a product of
planes for every splitting and a point of a plane for every empty subset, with associativity,
symmetry and unit isomorphisms that commute with both compositions and both families of units.
Over two points of either preorder it is a level diagram on the other one. Grids with the
same data are equal.

## Main definitions

* `BraidedDualizability.BrTensModel.GridData`: grids.
* `BraidedDualizability.BrTensModel.GridData.level`, `GridData.colLevel`: the level diagrams of a
  row and of a column.
* `BraidedDualizability.BrTensModel.GridData.IsMorita`: the Morita condition.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

set_option genSizeOf false in
set_option genInjectivity false in
/-- A grid: planes over the subsets of `m` points with products and points of planes, associative,
symmetric and unital compatibly with both compositions. -/
structure GridData (k : Type u) [Field k] (m : ℕ) (P Q : Type) [Preorder P] [Preorder Q] where
  /-- The plane of a subset. -/
  plane : (Fin m → Bool) → Plane k P Q
  /-- The product of a splitting. -/
  prod : ∀ {T U W : Fin m → Bool}, IsColourSum T U W →
    PlaneProduct (plane T) (plane U) (plane W)
  /-- The point at an empty subset. -/
  one : ∀ {S : Fin m → Bool}, IsColourEmpty S → PlanePoint (plane S)
  /-- Products are associative. -/
  α : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W)
    (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : (plane T).Cell i j h p q g) (Y : (plane U).Cell i j h p q g)
    (Z : (plane V).Cell i j h p q g),
    (prod h₂).obj g h ((prod h₁).obj g h X Y) Z ≅ (prod h₄).obj g h X ((prod h₃).obj g h Y Z)
  /-- Products are symmetric. -/
  σ : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (plane T).Cell i j h p q g)
    (Y : (plane U).Cell i j h p q g),
    (prod h₁).obj g h X Y ≅ (prod h₂).obj g h Y X
  /-- The point is a unit on the left. -/
  υ : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S)
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (plane S).Cell i j h p q g),
    (prod h₁).obj g h ((one hE).cell i j h p q g) X ≅ X
  /-- Associativity is natural. -/
  α_naturality : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU)
    (h₂ : IsColourSum TU V W) (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W)
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    {X X' : (plane T).Cell i j h p q g} (f : X ⟶ X')
    {Y Y' : (plane U).Cell i j h p q g} (f' : Y ⟶ Y')
    {Z Z' : (plane V).Cell i j h p q g} (f'' : Z ⟶ Z'),
    (prod h₂).map g h ((prod h₁).map g h f f') f'' ≫ (α h₁ h₂ h₃ h₄ g h X' Y' Z').hom =
      (α h₁ h₂ h₃ h₄ g h X Y Z).hom ≫ (prod h₄).map g h f ((prod h₃).map g h f' f'')
  /-- Symmetry is natural. -/
  σ_naturality : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) {X X' : (plane T).Cell i j h p q g} (f : X ⟶ X')
    {Y Y' : (plane U).Cell i j h p q g} (f' : Y ⟶ Y'),
    (prod h₁).map g h f f' ≫ (σ h₁ h₂ g h X' Y').hom =
      (σ h₁ h₂ g h X Y).hom ≫ (prod h₂).map g h f' f
  /-- The unit isomorphism is natural. -/
  υ_naturality : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S)
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) {X X' : (plane S).Cell i j h p q g} (f : X ⟶ X'),
    (prod h₁).map g h (𝟙 ((one hE).cell i j h p q g)) f ≫ (υ hE h₁ g h X').hom =
      (υ hE h₁ g h X).hom ≫ f
  /-- Associativity commutes with composition along `P`. -/
  α_comp : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU)
    (h₂ : IsColourSum TU V W) (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W)
    {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (plane T).Cell i j h p q g) (Y : (plane U).Cell i j h p q g)
    (Z : (plane V).Cell i j h p q g) (X' : (plane T).Cell j l h' p q g)
    (Y' : (plane U).Cell j l h' p q g) (Z' : (plane V).Cell j l h' p q g),
    (((prod h₂).row p q g).interchange h h' _ _ _ _).hom ≫
        (prod h₂).map g (h.trans h') (((prod h₁).row p q g).interchange h h' X Y X' Y').hom (𝟙 _) ≫
          (α h₁ h₂ h₃ h₄ g (h.trans h') _ _ _).hom =
      ((plane W).row p q g).mulHom h h' (α h₁ h₂ h₃ h₄ g h X Y Z).hom
          (α h₁ h₂ h₃ h₄ g h' X' Y' Z').hom ≫
        (((prod h₄).row p q g).interchange h h' _ _ _ _).hom ≫
          (prod h₄).map g (h.trans h') (𝟙 _) (((prod h₃).row p q g).interchange h h' Y Z Y' Z').hom
  /-- Associativity respects units along `P`. -/
  α_unit : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU)
    (h₂ : IsColourSum TU V W) (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W)
    {p q : Q} (g : p ≤ q) (i : P),
    (((prod h₂).row p q g).unitIso i).hom ≫
        (prod h₂).map g le_rfl (((prod h₁).row p q g).unitIso i).hom (𝟙 _) ≫
          (α h₁ h₂ h₃ h₄ g le_rfl _ _ _).hom =
      (((prod h₄).row p q g).unitIso i).hom ≫
        (prod h₄).map g le_rfl (𝟙 _) (((prod h₃).row p q g).unitIso i).hom
  /-- Associativity commutes with composition along `Q`. -/
  α_vcomp : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU)
    (h₂ : IsColourSum TU V W) (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W)
    {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : (plane T).Cell i j h p q g) (Y : (plane U).Cell i j h p q g)
    (Z : (plane V).Cell i j h p q g) (X' : (plane T).Cell i j h q r g')
    (Y' : (plane U).Cell i j h q r g') (Z' : (plane V).Cell i j h q r g'),
    ((prod h₂).vinterchange g g' h _ _ _ _).hom ≫
        (prod h₂).map (g.trans g') h ((prod h₁).vinterchange g g' h X Y X' Y').hom (𝟙 _) ≫
          (α h₁ h₂ h₃ h₄ (g.trans g') h _ _ _).hom =
      ((plane W).vprod g g').map h (α h₁ h₂ h₃ h₄ g h X Y Z).hom
          (α h₁ h₂ h₃ h₄ g' h X' Y' Z').hom ≫
        ((prod h₄).vinterchange g g' h _ _ _ _).hom ≫
          (prod h₄).map (g.trans g') h (𝟙 _) ((prod h₃).vinterchange g g' h Y Z Y' Z').hom
  /-- Associativity respects units along `Q`. -/
  α_vunit : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU)
    (h₂ : IsColourSum TU V W) (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W)
    (p : Q) {i j : P} (h : i ≤ j),
    ((prod h₂).vunitIso p h).hom ≫
        (prod h₂).map le_rfl h ((prod h₁).vunitIso p h).hom (𝟙 _) ≫
          (α h₁ h₂ h₃ h₄ le_rfl h _ _ _).hom =
      ((prod h₄).vunitIso p h).hom ≫
        (prod h₄).map le_rfl h (𝟙 _) ((prod h₃).vunitIso p h).hom
  /-- Symmetry commutes with composition along `P`. -/
  σ_comp : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (plane T).Cell i j h p q g)
    (Y : (plane U).Cell i j h p q g) (X' : (plane T).Cell j l h' p q g)
    (Y' : (plane U).Cell j l h' p q g),
    (((prod h₁).row p q g).interchange h h' X Y X' Y').hom ≫
        (σ h₁ h₂ g (h.trans h') _ _).hom =
      ((plane W).row p q g).mulHom h h' (σ h₁ h₂ g h X Y).hom (σ h₁ h₂ g h' X' Y').hom ≫
        (((prod h₂).row p q g).interchange h h' Y X Y' X').hom
  /-- Symmetry respects units along `P`. -/
  σ_unit : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    {p q : Q} (g : p ≤ q) (i : P),
    (((prod h₁).row p q g).unitIso i).hom ≫ (σ h₁ h₂ g le_rfl _ _).hom =
      (((prod h₂).row p q g).unitIso i).hom
  /-- Symmetry commutes with composition along `Q`. -/
  σ_vcomp : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j) (X : (plane T).Cell i j h p q g)
    (Y : (plane U).Cell i j h p q g) (X' : (plane T).Cell i j h q r g')
    (Y' : (plane U).Cell i j h q r g'),
    ((prod h₁).vinterchange g g' h X Y X' Y').hom ≫ (σ h₁ h₂ (g.trans g') h _ _).hom =
      ((plane W).vprod g g').map h (σ h₁ h₂ g h X Y).hom (σ h₁ h₂ g' h X' Y').hom ≫
        ((prod h₂).vinterchange g g' h Y X Y' X').hom
  /-- Symmetry respects units along `Q`. -/
  σ_vunit : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    (p : Q) {i j : P} (h : i ≤ j),
    ((prod h₁).vunitIso p h).hom ≫ (σ h₁ h₂ le_rfl h _ _).hom = ((prod h₂).vunitIso p h).hom
  /-- The unit isomorphism commutes with composition along `P`. -/
  υ_comp : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S)
    {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (plane S).Cell i j h p q g) (X' : (plane S).Cell j l h' p q g),
    (((prod h₁).row p q g).interchange h h' _ X _ X').hom ≫
        (prod h₁).map g (h.trans h') (((one hE).row p q g).compIso h h').hom (𝟙 _) ≫
          (υ hE h₁ g (h.trans h') _).hom =
      ((plane S).row p q g).mulHom h h' (υ hE h₁ g h X).hom (υ hE h₁ g h' X').hom
  /-- The unit isomorphism respects units along `P`. -/
  υ_unit : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S)
    {p q : Q} (g : p ≤ q) (i : P),
    (((prod h₁).row p q g).unitIso i).hom ≫
        (prod h₁).map g le_rfl (((one hE).row p q g).unitIso i).hom (𝟙 _) ≫
          (υ hE h₁ g le_rfl _).hom = 𝟙 _
  /-- The unit isomorphism commutes with composition along `Q`. -/
  υ_vcomp : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S)
    {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : (plane S).Cell i j h p q g) (X' : (plane S).Cell i j h q r g'),
    ((prod h₁).vinterchange g g' h _ X _ X').hom ≫
        (prod h₁).map (g.trans g') h ((one hE).vcompIso g g' h).hom (𝟙 _) ≫
          (υ hE h₁ (g.trans g') h _).hom =
      ((plane S).vprod g g').map h (υ hE h₁ g h X).hom (υ hE h₁ g' h X').hom
  /-- The unit isomorphism respects units along `Q`. -/
  υ_vunit : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S)
    (p : Q) {i j : P} (h : i ≤ j),
    ((prod h₁).vunitIso p h).hom ≫
        (prod h₁).map le_rfl h ((one hE).vunitIso p h).hom (𝟙 _) ≫
          (υ hE h₁ le_rfl h _).hom = 𝟙 _
  /-- The pentagon. -/
  α_pentagon : ∀ {T U V R TU UV VR TUV UVR W : Fin m → Bool} (a : IsColourSum T U TU)
    (b : IsColourSum TU V TUV) (c : IsColourSum TUV R W) (d : IsColourSum U V UV)
    (e : IsColourSum T UV TUV) (f : IsColourSum UV R UVR) (f' : IsColourSum T UVR W)
    (a' : IsColourSum V R VR) (b' : IsColourSum U VR UVR) (c' : IsColourSum TU VR W)
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (plane T).Cell i j h p q g)
    (Y : (plane U).Cell i j h p q g) (Z : (plane V).Cell i j h p q g)
    (O : (plane R).Cell i j h p q g),
    (prod c).map g h (α a b d e g h X Y Z).hom (𝟙 O) ≫ (α e c f f' g h X _ O).hom ≫
        (prod f').map g h (𝟙 X) (α d f a' b' g h Y Z O).hom =
      (α b c a' c' g h _ Z O).hom ≫ (α a c' b' f' g h X Y _).hom
  /-- The hexagon. -/
  σ_hexagon : ∀ {T U V TU UV TV W : Fin m → Bool} (a : IsColourSum T U TU)
    (b : IsColourSum TU V W) (c : IsColourSum U V UV) (d : IsColourSum T UV W)
    (e : IsColourSum UV T W) (f : IsColourSum U T TU) (a' : IsColourSum T V TV)
    (b' : IsColourSum U TV W) (c' : IsColourSum V T TV)
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (plane T).Cell i j h p q g)
    (Y : (plane U).Cell i j h p q g) (Z : (plane V).Cell i j h p q g),
    (α a b c d g h X Y Z).hom ≫ (σ d e g h X _).hom ≫ (α c e c' b' g h Y Z X).hom =
      (prod b).map g h (σ a f g h X Y).hom (𝟙 Z) ≫ (α f b a' b' g h Y X Z).hom ≫
        (prod b').map g h (𝟙 Y) (σ a' c' g h X Z).hom
  /-- Symmetry is an involution. -/
  σ_σ : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (plane T).Cell i j h p q g)
    (Y : (plane U).Cell i j h p q g),
    (σ h₁ h₂ g h X Y).hom ≫ (σ h₂ h₁ g h Y X).hom = 𝟙 _
  /-- The triangle. -/
  α_υ : ∀ {E T U W : Fin m → Bool} (hE : IsColourEmpty E) (a : IsColourSum E T T)
    (b : IsColourSum T U W) (c : IsColourSum E W W)
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (plane T).Cell i j h p q g)
    (Y : (plane U).Cell i j h p q g),
    (α a b b c g h _ X Y).hom ≫ (υ hE c g h _).hom = (prod b).map g h (υ hE a g h X).hom (𝟙 Y)

namespace GridData

variable {k : Type u} [Field k] {m m' m'' : ℕ} {P Q P' Q' P'' Q'' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] [Preorder P''] [Preorder Q''] (L : GridData k m P Q)

/-- The product of two cells. -/
abbrev times {T U W : Fin m → Bool} (s : IsColourSum T U W) {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j) (X : (L.plane T).Cell i j h p q g) (Y : (L.plane U).Cell i j h p q g) :
    (L.plane W).Cell i j h p q g :=
  (L.prod s).obj g h X Y

/-- The level diagram on `P` over two points of `Q`. -/
def level (p q : Q) (g : p ≤ q) : LevelData k m P where
  collage S := (L.plane S).row p q g
  prod s := (L.prod s).row p q g
  one hS := (L.one hS).row p q g
  α h₁ h₂ h₃ h₄ := L.α h₁ h₂ h₃ h₄ g
  σ h₁ h₂ := L.σ h₁ h₂ g
  υ hE h₁ := L.υ hE h₁ g
  α_naturality h₁ h₂ h₃ h₄ := L.α_naturality h₁ h₂ h₃ h₄ g
  σ_naturality h₁ h₂ := L.σ_naturality h₁ h₂ g
  υ_naturality hE h₁ := L.υ_naturality hE h₁ g
  α_comp h₁ h₂ h₃ h₄ := L.α_comp h₁ h₂ h₃ h₄ g
  α_unit h₁ h₂ h₃ h₄ := L.α_unit h₁ h₂ h₃ h₄ g
  σ_comp h₁ h₂ := L.σ_comp h₁ h₂ g
  σ_unit h₁ h₂ := L.σ_unit h₁ h₂ g
  υ_comp hE h₁ := L.υ_comp hE h₁ g
  υ_unit hE h₁ := L.υ_unit hE h₁ g
  α_pentagon a b c d e f f' a' b' c' := L.α_pentagon a b c d e f f' a' b' c' g
  σ_hexagon a b c d e f a' b' c' := L.σ_hexagon a b c d e f a' b' c' g
  σ_σ h₁ h₂ := L.σ_σ h₁ h₂ g
  α_υ hE a b c := L.α_υ hE a b c g

/-- The level diagram on `Q` over two points of `P`. -/
def colLevel (i j : P) (h : i ≤ j) : LevelData k m Q where
  collage S := (L.plane S).col i j h
  prod s := (L.prod s).col i j h
  one hS := (L.one hS).col i j h
  α h₁ h₂ h₃ h₄ _ _ g := L.α h₁ h₂ h₃ h₄ g h
  σ h₁ h₂ _ _ g := L.σ h₁ h₂ g h
  υ hE h₁ _ _ g := L.υ hE h₁ g h
  α_naturality h₁ h₂ h₃ h₄ _ _ g := L.α_naturality h₁ h₂ h₃ h₄ g h
  σ_naturality h₁ h₂ _ _ g := L.σ_naturality h₁ h₂ g h
  υ_naturality hE h₁ _ _ g := L.υ_naturality hE h₁ g h
  α_comp h₁ h₂ h₃ h₄ _ _ _ g g' := L.α_vcomp h₁ h₂ h₃ h₄ g g' h
  α_unit h₁ h₂ h₃ h₄ p := L.α_vunit h₁ h₂ h₃ h₄ p h
  σ_comp h₁ h₂ _ _ _ g g' := L.σ_vcomp h₁ h₂ g g' h
  σ_unit h₁ h₂ p := L.σ_vunit h₁ h₂ p h
  υ_comp hE h₁ _ _ _ g g' := L.υ_vcomp hE h₁ g g' h
  υ_unit hE h₁ p := L.υ_vunit hE h₁ p h
  α_pentagon a b c d e f f' a' b' c' _ _ g := L.α_pentagon a b c d e f f' a' b' c' g h
  σ_hexagon a b c d e f a' b' c' _ _ g := L.σ_hexagon a b c d e f a' b' c' g h
  σ_σ h₁ h₂ _ _ g := L.σ_σ h₁ h₂ g h
  α_υ hE a b c _ _ g := L.α_υ hE a b c g h

/-- Restriction along a map of subsets and monotone maps of both preorders. -/
def pullback (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) : GridData k m' P' Q' where
  plane S := (L.plane (φ.toFun S)).restrict f e
  prod s := (L.prod (φ.map_sum s)).restrict f e
  one hS := (L.one (φ.map_empty hS)).restrict f e
  α h₁ h₂ h₃ h₄ _ _ g _ _ h := L.α (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃) (φ.map_sum h₄)
    (e.monotone g) (f.monotone h)
  σ h₁ h₂ _ _ g _ _ h := L.σ (φ.map_sum h₁) (φ.map_sum h₂) (e.monotone g) (f.monotone h)
  υ hE h₁ _ _ g _ _ h := L.υ (φ.map_empty hE) (φ.map_sum h₁) (e.monotone g) (f.monotone h)
  α_naturality h₁ h₂ h₃ h₄ _ _ g _ _ h := L.α_naturality (φ.map_sum h₁) (φ.map_sum h₂)
    (φ.map_sum h₃) (φ.map_sum h₄) (e.monotone g) (f.monotone h)
  σ_naturality h₁ h₂ _ _ g _ _ h :=
    L.σ_naturality (φ.map_sum h₁) (φ.map_sum h₂) (e.monotone g) (f.monotone h)
  υ_naturality hE h₁ _ _ g _ _ h :=
    L.υ_naturality (φ.map_empty hE) (φ.map_sum h₁) (e.monotone g) (f.monotone h)
  α_comp h₁ h₂ h₃ h₄ _ _ g _ _ _ h h' := L.α_comp (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃)
    (φ.map_sum h₄) (e.monotone g) (f.monotone h) (f.monotone h')
  α_unit h₁ h₂ h₃ h₄ _ _ g i := L.α_unit (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃)
    (φ.map_sum h₄) (e.monotone g) (f i)
  α_vcomp h₁ h₂ h₃ h₄ _ _ _ g g' _ _ h := L.α_vcomp (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃)
    (φ.map_sum h₄) (e.monotone g) (e.monotone g') (f.monotone h)
  α_vunit h₁ h₂ h₃ h₄ p _ _ h := L.α_vunit (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃)
    (φ.map_sum h₄) (e p) (f.monotone h)
  σ_comp h₁ h₂ _ _ g _ _ _ h h' := L.σ_comp (φ.map_sum h₁) (φ.map_sum h₂) (e.monotone g)
    (f.monotone h) (f.monotone h')
  σ_unit h₁ h₂ _ _ g i := L.σ_unit (φ.map_sum h₁) (φ.map_sum h₂) (e.monotone g) (f i)
  σ_vcomp h₁ h₂ _ _ _ g g' _ _ h := L.σ_vcomp (φ.map_sum h₁) (φ.map_sum h₂) (e.monotone g)
    (e.monotone g') (f.monotone h)
  σ_vunit h₁ h₂ p _ _ h := L.σ_vunit (φ.map_sum h₁) (φ.map_sum h₂) (e p) (f.monotone h)
  υ_comp hE h₁ _ _ g _ _ _ h h' := L.υ_comp (φ.map_empty hE) (φ.map_sum h₁) (e.monotone g)
    (f.monotone h) (f.monotone h')
  υ_unit hE h₁ _ _ g i := L.υ_unit (φ.map_empty hE) (φ.map_sum h₁) (e.monotone g) (f i)
  υ_vcomp hE h₁ _ _ _ g g' _ _ h := L.υ_vcomp (φ.map_empty hE) (φ.map_sum h₁) (e.monotone g)
    (e.monotone g') (f.monotone h)
  υ_vunit hE h₁ p _ _ h := L.υ_vunit (φ.map_empty hE) (φ.map_sum h₁) (e p) (f.monotone h)
  α_pentagon a b c d e₁ f₁ f₂ a' b' c' _ _ g _ _ h := L.α_pentagon (φ.map_sum a) (φ.map_sum b)
    (φ.map_sum c) (φ.map_sum d) (φ.map_sum e₁) (φ.map_sum f₁) (φ.map_sum f₂) (φ.map_sum a')
    (φ.map_sum b') (φ.map_sum c') (e.monotone g) (f.monotone h)
  σ_hexagon a b c d e₁ f₁ a' b' c' _ _ g _ _ h := L.σ_hexagon (φ.map_sum a) (φ.map_sum b)
    (φ.map_sum c) (φ.map_sum d) (φ.map_sum e₁) (φ.map_sum f₁) (φ.map_sum a') (φ.map_sum b')
    (φ.map_sum c') (e.monotone g) (f.monotone h)
  σ_σ h₁ h₂ _ _ g _ _ h := L.σ_σ (φ.map_sum h₁) (φ.map_sum h₂) (e.monotone g) (f.monotone h)
  α_υ hE a b c _ _ g _ _ h := L.α_υ (φ.map_empty hE) (φ.map_sum a) (φ.map_sum b) (φ.map_sum c)
    (e.monotone g) (f.monotone h)

/-- Grids with the same planes, products, points and isomorphisms are equal. -/
theorem ext_of_heq {L L' : GridData k m P Q} (plane : ∀ S, L.plane S = L'.plane S)
    (prod : ∀ {T U W} (s : IsColourSum T U W), HEq (L.prod s) (L'.prod s))
    (one : ∀ {S} (hS : IsColourEmpty S), HEq (L.one hS) (L'.one hS))
    (hα : ∀ {T U V TU UV W} (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W)
      (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W) {p q : Q} (g : p ≤ q) {i j : P}
      (h : i ≤ j), HEq (L.α h₁ h₂ h₃ h₄ g h) (L'.α h₁ h₂ h₃ h₄ g h))
    (hσ : ∀ {T U W} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W) {p q : Q} (g : p ≤ q)
      {i j : P} (h : i ≤ j), HEq (L.σ h₁ h₂ g h) (L'.σ h₁ h₂ g h))
    (hυ : ∀ {E S} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S) {p q : Q} (g : p ≤ q)
      {i j : P} (h : i ≤ j), HEq (L.υ hE h₁ g h) (L'.υ hE h₁ g h)) :
    L = L' := by
  obtain ⟨A, B, O, a, s, v⟩ := L
  obtain ⟨A', B', O', a', s', v'⟩ := L'
  obtain rfl : A = A' := funext plane
  obtain rfl : @B = @B' := by
    funext T U W e
    exact eq_of_heq (prod e)
  obtain rfl : @O = @O' := by
    funext S hS
    exact eq_of_heq (one hS)
  obtain rfl : @a = @a' := by
    funext T U V TU UV W h₁ h₂ h₃ h₄ p q g i j h
    exact eq_of_heq (hα h₁ h₂ h₃ h₄ g h)
  obtain rfl : @s = @s' := by
    funext T U W h₁ h₂ p q g i j h
    exact eq_of_heq (hσ h₁ h₂ g h)
  obtain rfl : @v = @v' := by
    funext E S hE h₁ p q g i j h
    exact eq_of_heq (hυ hE h₁ g h)
  rfl

/-- Restriction along the identities changes nothing. -/
theorem pullback_id : L.pullback (ColourMap.id m) OrderHom.id OrderHom.id = L :=
  ext_of_heq (fun S ↦ (L.plane S).restrict_id) (fun s ↦ (L.prod s).heq_restrict_id)
    (fun hS ↦ (L.one hS).heq_restrict_id) (fun _ _ _ _ _ _ _ _ _ _ ↦ HEq.rfl)
    (fun _ _ _ _ _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ _ _ _ _ ↦ HEq.rfl

/-- Restriction is strictly functorial. -/
theorem pullback_pullback (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q)
    (ψ : ColourMap m'' m') (f' : P'' →o P') (e' : Q'' →o Q') :
    (L.pullback φ f e).pullback ψ f' e' = L.pullback (ψ.comp φ) (f.comp f') (e.comp e') :=
  ext_of_heq (fun S ↦ (L.plane _).restrict_restrict f e f' e')
    (fun s ↦ (L.prod _).heq_restrict_restrict f e f' e')
    (fun hS ↦ (L.one _).heq_restrict_restrict f e f' e') (fun _ _ _ _ _ _ _ _ _ _ ↦ HEq.rfl)
    (fun _ _ _ _ _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ _ _ _ _ ↦ HEq.rfl

/-- The rows of a restriction are the restrictions of the rows. -/
theorem level_pullback (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) (p q : Q') (g : p ≤ q) :
    (L.pullback φ f e).level p q g = (L.level (e p) (e q) (e.monotone g)).pullback φ f := rfl

/-- The columns of a restriction are the restrictions of the columns. -/
theorem colLevel_pullback (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) (i j : P') (h : i ≤ j) :
    (L.pullback φ f e).colLevel i j h = (L.colLevel (f i) (f j) (f.monotone h)).pullback φ e := rfl

/-- A grid is one of the Morita 4-category: its planes are, every product is a Deligne–Kelly
product on each box and the points generate freely. -/
structure IsMorita : Prop where
  /-- The planes are Morita. -/
  plane : ∀ S, (L.plane S).IsMorita
  /-- Products are Deligne–Kelly products on every box. -/
  isDeligneProduct : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) (p q : Q) (g : p ≤ q)
    (i j : P) (h : i ≤ j), IsDeligneKellyProduct k (((L.prod s).row p q g).functor i j h)
  /-- The cells of a point generate freely. -/
  isFreeOn : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) (p q : Q) (g : p ≤ q) (i j : P)
    (h : i ≤ j), IsFreeOn k ((L.one hS).cell i j h p q g)

variable {L}

/-- The rows of a Morita grid are Morita levels. -/
theorem IsMorita.level (hL : L.IsMorita) (p q : Q) (g : p ≤ q) :
    (L.level p q g).IsMoritaLevel where
  isMoritaDiagram S := (hL.plane S).row p q g
  isDeligneProduct s := hL.isDeligneProduct s p q g
  isUnitCollage hS := hL.isFreeOn hS p q g

/-- The columns of a Morita grid are Morita levels. -/
theorem IsMorita.colLevel (hL : L.IsMorita) (i j : P) (h : i ≤ j) :
    (L.colLevel i j h).IsMoritaLevel where
  isMoritaDiagram S := (hL.plane S).col i j h
  isDeligneProduct s p q g := hL.isDeligneProduct s p q g i j h
  isUnitCollage hS p q g := hL.isFreeOn hS p q g i j h

/-- A grid is Morita when all its rows and columns are Morita levels. -/
theorem isMorita_of_levels (hrow : ∀ p q g, (L.level p q g).IsMoritaLevel)
    (hcol : ∀ i j h, (L.colLevel i j h).IsMoritaLevel) : L.IsMorita where
  plane S :=
    { row := fun p q g ↦ (hrow p q g).isMoritaDiagram S
      col := fun i j h ↦ (hcol i j h).isMoritaDiagram S }
  isDeligneProduct s p q g := (hrow p q g).isDeligneProduct s
  isFreeOn hS p q g := (hrow p q g).isUnitCollage hS

/-- Restrictions of Morita grids are Morita. -/
theorem IsMorita.pullback (hL : L.IsMorita) (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) :
    (L.pullback φ f e).IsMorita where
  plane S := (hL.plane (φ.toFun S)).restrict f e
  isDeligneProduct s p q g i j h :=
    hL.isDeligneProduct (φ.map_sum s) (e p) (e q) (e.monotone g) (f i) (f j) (f.monotone h)
  isFreeOn hS p q g i j h :=
    hL.isFreeOn (φ.map_empty hS) (e p) (e q) (e.monotone g) (f i) (f j) (f.monotone h)

end GridData

end BraidedDualizability.BrTensModel

end
