import Canon.PrTensor.Presentation.Proofs.Model.TuplePairing
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.ProductSquare
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PureProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.SplitBases

/-!
# Squares of products from pairings of spans

Three products of spans that are componentwise on pure cells, one at each colour of a splitting,
and three pairings along the splitting, with a natural exchange between the two kinds of products
which is componentwise on pure cells, make a square: the exchange commutes with composition and
units, because it does so on pure cells, which span.

## Main definitions

* `BraidedDualizability.BrTensModel.PureComparison`: products which are componentwise on pure
  cells.
* `BraidedDualizability.BrTensModel.PairingExchange`: the exchanges.
* `BraidedDualizability.BrTensModel.PairingExchange.square`: the square.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P]
  {B₀ B₁ B₂ : Fin m → Collage k P} {Φ : ∀ a, CollageProduct (B₀ a) (B₁ a) (B₂ a)}
  {S T U W : Fin m → Bool}

/-- A product of the collages of three spans which is the componentwise one on pure cells. -/
structure PureComparison (Φ : ∀ a, CollageProduct (B₀ a) (B₁ a) (B₂ a)) {X₀ : CollageSpan B₀ S}
    {X₁ : CollageSpan B₁ S} {X₂ : CollageSpan B₂ S}
    (Ψ : CollageProduct X₀.collage X₁.collage X₂.collage) where
  /-- Products of pure cells are pure. -/
  c : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B₀ S i j h) (y : TupleCell B₁ S i j h),
    Ψ.obj h ((X₀.pure i j h).obj x) ((X₁.pure i j h).obj y) ≅
      (X₂.pure i j h).obj (tupleProd Φ h x y)
  /-- Exchange is componentwise on pure cells. -/
  c_comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B₀ S i j h)
    (y : TupleCell B₁ S i j h) (x' : TupleCell B₀ S j l h') (y' : TupleCell B₁ S j l h'),
    (Ψ.interchange h h' _ _ _ _).hom ≫
        Ψ.map (h.trans h') (X₀.μ h h' x x').hom (X₁.μ h h' y y').hom ≫
          (c (h.trans h') (TupleCell.mul h h' x x') (TupleCell.mul h h' y y')).hom =
      X₂.collage.mulHom h h' (c h x y).hom (c h' x' y').hom ≫ (X₂.μ h h' _ _).hom ≫
        (X₂.pure i l (h.trans h')).map (tupleInterchange Φ h h' x y x' y').hom
  /-- The product of units is componentwise on pure cells. -/
  c_unit : ∀ i : P,
    (Ψ.unitIso i).hom ≫ Ψ.map le_rfl (X₀.ε i).hom (X₁.ε i).hom ≫
        (c le_rfl (TupleCell.unit B₀ S i) (TupleCell.unit B₁ S i)).hom =
      (X₂.ε i).hom ≫ (X₂.pure i i le_rfl).map (tupleUnit S Φ i).hom

variable {d : IsColourSum T U W}
  {X₀ : CollageSpan B₀ T} {X₁ : CollageSpan B₁ T} {X₂ : CollageSpan B₂ T}
  {Y₀ : CollageSpan B₀ U} {Y₁ : CollageSpan B₁ U} {Y₂ : CollageSpan B₂ U}
  {Z₀ : CollageSpan B₀ W} {Z₁ : CollageSpan B₁ W} {Z₂ : CollageSpan B₂ W}
  {ΨX : CollageProduct X₀.collage X₁.collage X₂.collage}
  {ΨY : CollageProduct Y₀.collage Y₁.collage Y₂.collage}
  {ΨZ : CollageProduct Z₀.collage Z₁.collage Z₂.collage}

/-- A natural exchange of pairings with products of spans which is componentwise on pure cells. -/
structure PairingExchange (π₀ : CollageSpan.Pairing d X₀ Y₀ Z₀)
    (π₁ : CollageSpan.Pairing d X₁ Y₁ Z₁) (π₂ : CollageSpan.Pairing d X₂ Y₂ Z₂)
    (aX : PureComparison Φ ΨX) (aY : PureComparison Φ ΨY) (aZ : PureComparison Φ ΨZ) where
  /-- The exchange. -/
  iso : ∀ {i j : P} (h : i ≤ j) (X : X₀.collage.Cell i j h) (Y : Y₀.collage.Cell i j h)
    (X' : X₁.collage.Cell i j h) (Y' : Y₁.collage.Cell i j h),
    ΨZ.obj h (π₀.prod.obj h X Y) (π₁.prod.obj h X' Y') ≅
      π₂.prod.obj h (ΨX.obj h X X') (ΨY.obj h Y Y')
  /-- It is natural. -/
  iso_naturality : ∀ {i j : P} (h : i ≤ j) {X X₁' : X₀.collage.Cell i j h} (f : X ⟶ X₁')
    {Y Y₁' : Y₀.collage.Cell i j h} (g : Y ⟶ Y₁') {X' X₂' : X₁.collage.Cell i j h}
    (f' : X' ⟶ X₂') {Y' Y₂' : Y₁.collage.Cell i j h} (g' : Y' ⟶ Y₂'),
    ΨZ.map h (π₀.prod.map h f g) (π₁.prod.map h f' g') ≫ (iso h X₁' Y₁' X₂' Y₂').hom =
      (iso h X Y X' Y').hom ≫ π₂.prod.map h (ΨX.map h f f') (ΨY.map h g g')
  /-- It is componentwise on pure cells. -/
  iso_pure : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B₀ W i j h) (y : TupleCell B₁ W i j h),
    (iso h _ _ _ _).hom ≫
        π₂.prod.map h (aX.c h ((TupleCell.left d i j h).obj x) ((TupleCell.left d i j h).obj y)).hom
            (aY.c h ((TupleCell.right d i j h).obj x) ((TupleCell.right d i j h).obj y)).hom ≫
          (π₂.ν h (tupleProd Φ h x y)).hom =
      ΨZ.map h (π₀.ν h x).hom (π₁.ν h y).hom ≫ (aZ.c h x y).hom

namespace PairingExchange

variable {π₀ : CollageSpan.Pairing d X₀ Y₀ Z₀} {π₁ : CollageSpan.Pairing d X₁ Y₁ Z₁}
  {π₂ : CollageSpan.Pairing d X₂ Y₂ Z₂} {aX : PureComparison Φ ΨX} {aY : PureComparison Φ ΨY}
  {aZ : PureComparison Φ ΨZ} (E : PairingExchange π₀ π₁ π₂ aX aY aZ) {i j l : P}

/-- On pure cells the exchange commutes with composition. -/
theorem iso_comp_pure (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B₀ W i j h)
    (y : TupleCell B₁ W i j h) (x' : TupleCell B₀ W j l h') (y' : TupleCell B₁ W j l h') :
    (ΨZ.interchange h h'
          (π₀.prod.obj h ((X₀.pure i j h).obj ((TupleCell.left d i j h).obj x))
            ((Y₀.pure i j h).obj ((TupleCell.right d i j h).obj x)))
          (π₁.prod.obj h ((X₁.pure i j h).obj ((TupleCell.left d i j h).obj y))
            ((Y₁.pure i j h).obj ((TupleCell.right d i j h).obj y)))
          (π₀.prod.obj h' ((X₀.pure j l h').obj ((TupleCell.left d j l h').obj x'))
            ((Y₀.pure j l h').obj ((TupleCell.right d j l h').obj x')))
          (π₁.prod.obj h' ((X₁.pure j l h').obj ((TupleCell.left d j l h').obj y'))
            ((Y₁.pure j l h').obj ((TupleCell.right d j l h').obj y')))).hom ≫
        ΨZ.map (h.trans h') (π₀.prod.interchange h h' _ _ _ _).hom
            (π₁.prod.interchange h h' _ _ _ _).hom ≫
          (E.iso (h.trans h') _ _ _ _).hom =
      Z₂.collage.mulHom h h' (E.iso h _ _ _ _).hom (E.iso h' _ _ _ _).hom ≫
        (π₂.prod.interchange h h' _ _ _ _).hom ≫
          π₂.prod.map (h.trans h') (ΨX.interchange h h' _ _ _ _).hom
            (ΨY.interchange h h' _ _ _ _).hom := by
  -- the comparisons, with the types in which they are composed
  obtain ⟨pX₀, hpX₀⟩ : ∃ e : X₀.collage.mul h h'
      ((X₀.pure i j h).obj ((TupleCell.left d i j h).obj x))
      ((X₀.pure j l h').obj ((TupleCell.left d j l h').obj x')) ≅
        (X₀.pure i l (h.trans h')).obj ((TupleCell.left d i l _).obj (TupleCell.mul h h' x x')),
      e = X₀.μ h h' _ _ := ⟨_, rfl⟩
  obtain ⟨pX₁, hpX₁⟩ : ∃ e : X₁.collage.mul h h'
      ((X₁.pure i j h).obj ((TupleCell.left d i j h).obj y))
      ((X₁.pure j l h').obj ((TupleCell.left d j l h').obj y')) ≅
        (X₁.pure i l (h.trans h')).obj ((TupleCell.left d i l _).obj (TupleCell.mul h h' y y')),
      e = X₁.μ h h' _ _ := ⟨_, rfl⟩
  obtain ⟨pY₀, hpY₀⟩ : ∃ e : Y₀.collage.mul h h'
      ((Y₀.pure i j h).obj ((TupleCell.right d i j h).obj x))
      ((Y₀.pure j l h').obj ((TupleCell.right d j l h').obj x')) ≅
        (Y₀.pure i l (h.trans h')).obj ((TupleCell.right d i l _).obj (TupleCell.mul h h' x x')),
      e = Y₀.μ h h' _ _ := ⟨_, rfl⟩
  obtain ⟨pY₁, hpY₁⟩ : ∃ e : Y₁.collage.mul h h'
      ((Y₁.pure i j h).obj ((TupleCell.right d i j h).obj y))
      ((Y₁.pure j l h').obj ((TupleCell.right d j l h').obj y')) ≅
        (Y₁.pure i l (h.trans h')).obj ((TupleCell.right d i l _).obj (TupleCell.mul h h' y y')),
      e = Y₁.μ h h' _ _ := ⟨_, rfl⟩
  obtain ⟨pX₂, hpX₂⟩ : ∃ e : X₂.collage.mul h h'
      ((X₂.pure i j h).obj ((TupleCell.left d i j h).obj (tupleProd Φ h x y)))
      ((X₂.pure j l h').obj ((TupleCell.left d j l h').obj (tupleProd Φ h' x' y'))) ≅
        (X₂.pure i l (h.trans h')).obj ((TupleCell.left d i l _).obj
          (TupleCell.mul h h' (tupleProd Φ h x y) (tupleProd Φ h' x' y'))),
      e = X₂.μ h h' _ _ := ⟨_, rfl⟩
  obtain ⟨pY₂, hpY₂⟩ : ∃ e : Y₂.collage.mul h h'
      ((Y₂.pure i j h).obj ((TupleCell.right d i j h).obj (tupleProd Φ h x y)))
      ((Y₂.pure j l h').obj ((TupleCell.right d j l h').obj (tupleProd Φ h' x' y'))) ≅
        (Y₂.pure i l (h.trans h')).obj ((TupleCell.right d i l _).obj
          (TupleCell.mul h h' (tupleProd Φ h x y) (tupleProd Φ h' x' y'))),
      e = Y₂.μ h h' _ _ := ⟨_, rfl⟩
  obtain ⟨cX, hcX⟩ : ∃ c : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B₀ W i j h)
      (y : TupleCell B₁ W i j h), ΨX.obj h ((X₀.pure i j h).obj ((TupleCell.left d i j h).obj x))
        ((X₁.pure i j h).obj ((TupleCell.left d i j h).obj y)) ≅
          (X₂.pure i j h).obj ((TupleCell.left d i j h).obj (tupleProd Φ h x y)),
      @c = fun {i j} h _ _ ↦ aX.c h _ _ := ⟨_, rfl⟩
  obtain ⟨cY, hcY⟩ : ∃ c : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B₀ W i j h)
      (y : TupleCell B₁ W i j h), ΨY.obj h ((Y₀.pure i j h).obj ((TupleCell.right d i j h).obj x))
        ((Y₁.pure i j h).obj ((TupleCell.right d i j h).obj y)) ≅
          (Y₂.pure i j h).obj ((TupleCell.right d i j h).obj (tupleProd Φ h x y)),
      @c = fun {i j} h _ _ ↦ aY.c h _ _ := ⟨_, rfl⟩
  have eP : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B₀ W i j h) (y : TupleCell B₁ W i j h),
      (E.iso h _ _ _ _).hom ≫ π₂.prod.map h (cX h x y).hom (cY h x y).hom ≫
          (π₂.ν h (tupleProd Φ h x y)).hom =
        ΨZ.map h (π₀.ν h x).hom (π₁.ν h y).hom ≫ (aZ.c h x y).hom := fun h x y ↦ by
    subst hcX hcY
    exact E.iso_pure h x y
  have e₀ : (π₀.prod.interchange h h' _ _ _ _).hom ≫ π₀.prod.map (h.trans h') pX₀.hom pY₀.hom ≫
      (π₀.ν (h.trans h') (TupleCell.mul h h' x x')).hom =
        Z₀.collage.mulHom h h' (π₀.ν h x).hom (π₀.ν h' x').hom ≫ (Z₀.μ h h' x x').hom := by
    subst hpX₀ hpY₀
    exact π₀.ν_comp h h' x x'
  have e₁ : (π₁.prod.interchange h h' _ _ _ _).hom ≫ π₁.prod.map (h.trans h') pX₁.hom pY₁.hom ≫
      (π₁.ν (h.trans h') (TupleCell.mul h h' y y')).hom =
        Z₁.collage.mulHom h h' (π₁.ν h y).hom (π₁.ν h' y').hom ≫ (Z₁.μ h h' y y').hom := by
    subst hpX₁ hpY₁
    exact π₁.ν_comp h h' y y'
  have eC : (π₂.prod.interchange h h' _ _ _ _).hom ≫ π₂.prod.map (h.trans h') pX₂.hom pY₂.hom ≫
      (π₂.ν (h.trans h') (TupleCell.mul h h' (tupleProd Φ h x y) (tupleProd Φ h' x' y'))).hom =
        Z₂.collage.mulHom h h' (π₂.ν h (tupleProd Φ h x y)).hom
          (π₂.ν h' (tupleProd Φ h' x' y')).hom ≫
            (Z₂.μ h h' (tupleProd Φ h x y) (tupleProd Φ h' x' y')).hom := by
    subst hpX₂ hpY₂
    exact π₂.ν_comp h h' (tupleProd Φ h x y) (tupleProd Φ h' x' y')
  have eX : (ΨX.interchange h h' _ _ _ _).hom ≫ ΨX.map (h.trans h') pX₀.hom pX₁.hom ≫
      (cX (h.trans h') (TupleCell.mul h h' x x') (TupleCell.mul h h' y y')).hom =
        X₂.collage.mulHom h h' (cX h x y).hom (cX h' x' y').hom ≫ pX₂.hom ≫
          (X₂.pure i l (h.trans h')).map
            ((TupleCell.left d i l _).map (tupleInterchange Φ h h' x y x' y').hom) := by
    subst hpX₀ hpX₁ hpX₂ hcX
    exact aX.c_comp h h' _ _ _ _
  have eY : (ΨY.interchange h h' _ _ _ _).hom ≫ ΨY.map (h.trans h') pY₀.hom pY₁.hom ≫
      (cY (h.trans h') (TupleCell.mul h h' x x') (TupleCell.mul h h' y y')).hom =
        Y₂.collage.mulHom h h' (cY h x y).hom (cY h' x' y').hom ≫ pY₂.hom ≫
          (Y₂.pure i l (h.trans h')).map
            ((TupleCell.right d i l _).map (tupleInterchange Φ h h' x y x' y').hom) := by
    subst hpY₀ hpY₁ hpY₂ hcY
    exact aY.c_comp h h' _ _ _ _
  let O := π₂.prod.mapIso (h.trans h') (ΨX.mapIso _ pX₀ pX₁) (ΨY.mapIso _ pY₀ pY₁) ≪≫
    π₂.prod.mapIso (h.trans h') (cX _ (TupleCell.mul h h' x x') (TupleCell.mul h h' y y'))
      (cY _ (TupleCell.mul h h' x x') (TupleCell.mul h h' y y')) ≪≫
    π₂.ν (h.trans h')
      (tupleProd Φ (h.trans h') (TupleCell.mul h h' x x') (TupleCell.mul h h' y y'))
  refine (cancel_mono O.hom).1 ?_
  simp only [O, Iso.trans_hom, CollageProduct.mapIso_hom, Category.assoc]
  rw [← reassoc_of% E.iso_naturality, eP, CollageProduct.map_comp_assoc,
    CollageProduct.map_comp_assoc, Category.assoc, Category.assoc, e₀, e₁,
    ← CollageProduct.map_comp_assoc, ← reassoc_of% ΨZ.interchange_naturality, aZ.c_comp]
  conv_rhs => rw [CollageProduct.map_comp_assoc, CollageProduct.map_comp_assoc, Category.assoc,
    Category.assoc, eX, eY, ← CollageProduct.map_comp_assoc, ← CollageProduct.map_comp_assoc,
    π₂.ν_naturality, ← reassoc_of% π₂.prod.interchange_naturality, reassoc_of% eC,
    Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, Category.assoc, Category.assoc, eP, eP]
  rw [Collage.mulHom_comp_assoc]

/-- The exchange commutes with composition. -/
theorem iso_comp (h : i ≤ j) (h' : j ≤ l) (A : X₀.collage.Cell i j h) (A' : Y₀.collage.Cell i j h)
    (A₁ : X₁.collage.Cell i j h) (A₁' : Y₁.collage.Cell i j h) (D : X₀.collage.Cell j l h')
    (D' : Y₀.collage.Cell j l h') (D₁ : X₁.collage.Cell j l h') (D₁' : Y₁.collage.Cell j l h') :
    (ΨZ.interchange h h' (π₀.prod.obj h A A') (π₁.prod.obj h A₁ A₁') (π₀.prod.obj h' D D')
          (π₁.prod.obj h' D₁ D₁')).hom ≫
        ΨZ.map (h.trans h') (π₀.prod.interchange h h' A A' D D').hom
            (π₁.prod.interchange h h' A₁ A₁' D₁ D₁').hom ≫
          (E.iso (h.trans h') _ _ _ _).hom =
      Z₂.collage.mulHom h h' (E.iso h A A' A₁ A₁').hom (E.iso h' D D' D₁ D₁').hom ≫
        (π₂.prod.interchange h h' _ _ _ _).hom ≫
          π₂.prod.map (h.trans h') (ΨX.interchange h h' A A₁ D D₁).hom
            (ΨY.interchange h h' A' A₁' D' D₁').hom := by
  let lhs : ∀ A A' A₁ A₁' D D' D₁ D₁',
      Z₂.collage.mul h h' (ΨZ.obj h (π₀.prod.obj h A A') (π₁.prod.obj h A₁ A₁'))
          (ΨZ.obj h' (π₀.prod.obj h' D D') (π₁.prod.obj h' D₁ D₁')) ⟶
        π₂.prod.obj (h.trans h')
          (ΨX.obj (h.trans h') (X₀.collage.mul h h' A D) (X₁.collage.mul h h' A₁ D₁))
          (ΨY.obj (h.trans h') (Y₀.collage.mul h h' A' D') (Y₁.collage.mul h h' A₁' D₁')) :=
    fun A A' A₁ A₁' D D' D₁ D₁' ↦ (ΨZ.interchange h h' _ _ _ _).hom ≫
      ΨZ.map (h.trans h') (π₀.prod.interchange h h' A A' D D').hom
          (π₁.prod.interchange h h' A₁ A₁' D₁ D₁').hom ≫
        (E.iso (h.trans h') _ _ _ _).hom
  let rhs : ∀ A A' A₁ A₁' D D' D₁ D₁',
      Z₂.collage.mul h h' (ΨZ.obj h (π₀.prod.obj h A A') (π₁.prod.obj h A₁ A₁'))
          (ΨZ.obj h' (π₀.prod.obj h' D D') (π₁.prod.obj h' D₁ D₁')) ⟶
        π₂.prod.obj (h.trans h')
          (ΨX.obj (h.trans h') (X₀.collage.mul h h' A D) (X₁.collage.mul h h' A₁ D₁))
          (ΨY.obj (h.trans h') (Y₀.collage.mul h h' A' D') (Y₁.collage.mul h h' A₁' D₁')) :=
    fun A A' A₁ A₁' D D' D₁ D₁' ↦
      Z₂.collage.mulHom h h' (E.iso h A A' A₁ A₁').hom (E.iso h' D D' D₁ D₁').hom ≫
        (π₂.prod.interchange h h' _ _ _ _).hom ≫
          π₂.prod.map (h.trans h') (ΨX.interchange h h' A A₁ D D₁).hom
            (ΨY.interchange h h' A' A₁' D' D₁').hom
  have hl : ∀ {A A₀} (a : A₀ ⟶ A) {A' A₀'} (a' : A₀' ⟶ A') {A₁ A₂} (b : A₂ ⟶ A₁) {A₁' A₂'}
      (b' : A₂' ⟶ A₁') {D D₀} (c : D₀ ⟶ D) {D' D₀'} (c' : D₀' ⟶ D') {D₁ D₂} (e : D₂ ⟶ D₁)
      {D₁' D₂'} (e' : D₂' ⟶ D₁'),
      Z₂.collage.mulHom h h' (ΨZ.map h (π₀.prod.map h a a') (π₁.prod.map h b b'))
          (ΨZ.map h' (π₀.prod.map h' c c') (π₁.prod.map h' e e')) ≫
        lhs A A' A₁ A₁' D D' D₁ D₁' =
      lhs A₀ A₀' A₂ A₂' D₀ D₀' D₂ D₂' ≫ π₂.prod.map (h.trans h')
        (ΨX.map (h.trans h') (X₀.collage.mulHom h h' a c) (X₁.collage.mulHom h h' b e))
        (ΨY.map (h.trans h') (Y₀.collage.mulHom h h' a' c') (Y₁.collage.mulHom h h' b' e')) := by
    intros
    simp only [lhs, Category.assoc]
    rw [reassoc_of% ΨZ.interchange_naturality, CollageProduct.map_comp_assoc,
      π₀.prod.interchange_naturality, π₁.prod.interchange_naturality,
      ← CollageProduct.map_comp_assoc, E.iso_naturality]
  have hr : ∀ {A A₀} (a : A₀ ⟶ A) {A' A₀'} (a' : A₀' ⟶ A') {A₁ A₂} (b : A₂ ⟶ A₁) {A₁' A₂'}
      (b' : A₂' ⟶ A₁') {D D₀} (c : D₀ ⟶ D) {D' D₀'} (c' : D₀' ⟶ D') {D₁ D₂} (e : D₂ ⟶ D₁)
      {D₁' D₂'} (e' : D₂' ⟶ D₁'),
      Z₂.collage.mulHom h h' (ΨZ.map h (π₀.prod.map h a a') (π₁.prod.map h b b'))
          (ΨZ.map h' (π₀.prod.map h' c c') (π₁.prod.map h' e e')) ≫
        rhs A A' A₁ A₁' D D' D₁ D₁' =
      rhs A₀ A₀' A₂ A₂' D₀ D₀' D₂ D₂' ≫ π₂.prod.map (h.trans h')
        (ΨX.map (h.trans h') (X₀.collage.mulHom h h' a c) (X₁.collage.mulHom h h' b e))
        (ΨY.map (h.trans h') (Y₀.collage.mulHom h h' a' c') (Y₁.collage.mulHom h h' b' e')) := by
    intros
    simp only [rhs, Category.assoc]
    rw [Collage.mulHom_comp_assoc, E.iso_naturality, E.iso_naturality,
      ← Collage.mulHom_comp_assoc, reassoc_of% π₂.prod.interchange_naturality,
      CollageProduct.map_comp, CollageProduct.map_comp, ΨX.interchange_naturality,
      ΨY.interchange_naturality]
  change lhs A A' A₁ A₁' D D' D₁ D₁' = rhs A A' A₁ A₁' D D' D₁ D₁'
  have hV : IsCocontinuousBilinear k (π₂.prod.functor i l (h.trans h')) :=
    ⟨π₂.prod.cocontinuous_left i l _, π₂.prod.cocontinuous_right i l _⟩
  refine IsBase.pair_app_eq (X₀.isTransformationBase i j h) (Y₀.isTransformationBase i j h)
    (TupleCell.split B₀ d i j h)
    ⟨π₀.prod.cocontinuous_left i j h, π₀.prod.cocontinuous_right i j h⟩
    ((ΨZ.cocontinuous_right i j h _).comp (Z₂.collage.cocontinuous_right h h' _))
    ((X₀.collage.cocontinuous_right h h' D).comp
      (ΨX.cocontinuous_right i l _ (X₁.collage.mul h h' A₁ D₁)))
    ((Y₀.collage.cocontinuous_right h h' D').comp
      (ΨY.cocontinuous_right i l _ (Y₁.collage.mul h h' A₁' D₁')))
    hV (fun A A' ↦ lhs A A' A₁ A₁' D D' D₁ D₁') (fun A A' ↦ rhs A A' A₁ A₁' D D' D₁ D₁')
    (fun {_ _} f {_ _} g ↦ ?_) (fun {_ _} f {_ _} g ↦ ?_) (fun x ↦ ?_) A A'
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, TensModel.bimap] using
      hl f g (𝟙 A₁) (𝟙 A₁') (𝟙 D) (𝟙 D') (𝟙 D₁) (𝟙 D₁')
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, TensModel.bimap] using
      hr f g (𝟙 A₁) (𝟙 A₁') (𝟙 D) (𝟙 D') (𝟙 D₁) (𝟙 D₁')
  refine IsBase.pair_app_eq (X₁.isTransformationBase i j h) (Y₁.isTransformationBase i j h)
    (TupleCell.split B₁ d i j h)
    ⟨π₁.prod.cocontinuous_left i j h, π₁.prod.cocontinuous_right i j h⟩
    ((ΨZ.cocontinuous_left i j h _).comp (Z₂.collage.cocontinuous_right h h' _))
    ((X₁.collage.cocontinuous_right h h' D₁).comp
      (ΨX.cocontinuous_left i l _ (X₀.collage.mul h h' _ D)))
    ((Y₁.collage.cocontinuous_right h h' D₁').comp
      (ΨY.cocontinuous_left i l _ (Y₀.collage.mul h h' _ D')))
    hV (fun A₁ A₁' ↦ lhs _ _ A₁ A₁' D D' D₁ D₁') (fun A₁ A₁' ↦ rhs _ _ A₁ A₁' D D' D₁ D₁')
    (fun {_ _} f {_ _} g ↦ ?_) (fun {_ _} f {_ _} g ↦ ?_) (fun y ↦ ?_) A₁ A₁'
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, TensModel.bimap] using
      hl (𝟙 _) (𝟙 _) f g (𝟙 D) (𝟙 D') (𝟙 D₁) (𝟙 D₁')
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, TensModel.bimap] using
      hr (𝟙 _) (𝟙 _) f g (𝟙 D) (𝟙 D') (𝟙 D₁) (𝟙 D₁')
  refine IsBase.pair_app_eq (X₀.isTransformationBase j l h') (Y₀.isTransformationBase j l h')
    (TupleCell.split B₀ d j l h')
    ⟨π₀.prod.cocontinuous_left j l h', π₀.prod.cocontinuous_right j l h'⟩
    ((ΨZ.cocontinuous_right j l h' _).comp (Z₂.collage.cocontinuous_left h h' _))
    ((X₀.collage.cocontinuous_left h h' _).comp
      (ΨX.cocontinuous_right i l _ (X₁.collage.mul h h' _ D₁)))
    ((Y₀.collage.cocontinuous_left h h' _).comp
      (ΨY.cocontinuous_right i l _ (Y₁.collage.mul h h' _ D₁')))
    hV (fun D D' ↦ lhs _ _ _ _ D D' D₁ D₁') (fun D D' ↦ rhs _ _ _ _ D D' D₁ D₁')
    (fun {_ _} f {_ _} g ↦ ?_) (fun {_ _} f {_ _} g ↦ ?_) (fun x' ↦ ?_) D D'
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, TensModel.bimap] using
      hl (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) f g (𝟙 D₁) (𝟙 D₁')
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, TensModel.bimap] using
      hr (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) f g (𝟙 D₁) (𝟙 D₁')
  refine IsBase.pair_app_eq (X₁.isTransformationBase j l h') (Y₁.isTransformationBase j l h')
    (TupleCell.split B₁ d j l h')
    ⟨π₁.prod.cocontinuous_left j l h', π₁.prod.cocontinuous_right j l h'⟩
    ((ΨZ.cocontinuous_left j l h' _).comp (Z₂.collage.cocontinuous_left h h' _))
    ((X₁.collage.cocontinuous_left h h' _).comp (ΨX.cocontinuous_left i l _ _))
    ((Y₁.collage.cocontinuous_left h h' _).comp (ΨY.cocontinuous_left i l _ _))
    hV (fun D₁ D₁' ↦ lhs _ _ _ _ _ _ D₁ D₁') (fun D₁ D₁' ↦ rhs _ _ _ _ _ _ D₁ D₁')
    (fun {_ _} f {_ _} g ↦ ?_) (fun {_ _} f {_ _} g ↦ ?_)
    (fun y' ↦ E.iso_comp_pure h h' x y x' y') D₁ D₁'
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, TensModel.bimap] using
      hl (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) f g
  · simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight, TensModel.bimap] using
      hr (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) f g

/-- The exchange respects units. -/
theorem iso_unit (i : P) :
    (ΨZ.unitIso i).hom ≫ ΨZ.map le_rfl (π₀.prod.unitIso i).hom (π₁.prod.unitIso i).hom ≫
        (E.iso le_rfl (X₀.collage.unit i) (Y₀.collage.unit i) (X₁.collage.unit i)
          (Y₁.collage.unit i)).hom =
      (π₂.prod.unitIso i).hom ≫
        π₂.prod.map le_rfl (ΨX.unitIso i).hom (ΨY.unitIso i).hom := by
  obtain ⟨pX₀, hpX₀⟩ : ∃ e : X₀.collage.unit i ≅ (X₀.pure i i le_rfl).obj
      ((TupleCell.left d i i le_rfl).obj (TupleCell.unit B₀ W i)), e = X₀.ε i := ⟨_, rfl⟩
  obtain ⟨pX₁, hpX₁⟩ : ∃ e : X₁.collage.unit i ≅ (X₁.pure i i le_rfl).obj
      ((TupleCell.left d i i le_rfl).obj (TupleCell.unit B₁ W i)), e = X₁.ε i := ⟨_, rfl⟩
  obtain ⟨pX₂, hpX₂⟩ : ∃ e : X₂.collage.unit i ≅ (X₂.pure i i le_rfl).obj
      ((TupleCell.left d i i le_rfl).obj (TupleCell.unit B₂ W i)), e = X₂.ε i := ⟨_, rfl⟩
  obtain ⟨pY₀, hpY₀⟩ : ∃ e : Y₀.collage.unit i ≅ (Y₀.pure i i le_rfl).obj
      ((TupleCell.right d i i le_rfl).obj (TupleCell.unit B₀ W i)), e = Y₀.ε i := ⟨_, rfl⟩
  obtain ⟨pY₁, hpY₁⟩ : ∃ e : Y₁.collage.unit i ≅ (Y₁.pure i i le_rfl).obj
      ((TupleCell.right d i i le_rfl).obj (TupleCell.unit B₁ W i)), e = Y₁.ε i := ⟨_, rfl⟩
  obtain ⟨pY₂, hpY₂⟩ : ∃ e : Y₂.collage.unit i ≅ (Y₂.pure i i le_rfl).obj
      ((TupleCell.right d i i le_rfl).obj (TupleCell.unit B₂ W i)), e = Y₂.ε i := ⟨_, rfl⟩
  obtain ⟨cX, hcX⟩ : ∃ c : ΨX.obj le_rfl
      ((X₀.pure i i le_rfl).obj ((TupleCell.left d i i le_rfl).obj (TupleCell.unit B₀ W i)))
      ((X₁.pure i i le_rfl).obj ((TupleCell.left d i i le_rfl).obj (TupleCell.unit B₁ W i))) ≅
        (X₂.pure i i le_rfl).obj ((TupleCell.left d i i le_rfl).obj
          (tupleProd Φ le_rfl (TupleCell.unit B₀ W i) (TupleCell.unit B₁ W i))),
      c = aX.c le_rfl _ _ := ⟨_, rfl⟩
  obtain ⟨cY, hcY⟩ : ∃ c : ΨY.obj le_rfl
      ((Y₀.pure i i le_rfl).obj ((TupleCell.right d i i le_rfl).obj (TupleCell.unit B₀ W i)))
      ((Y₁.pure i i le_rfl).obj ((TupleCell.right d i i le_rfl).obj (TupleCell.unit B₁ W i))) ≅
        (Y₂.pure i i le_rfl).obj ((TupleCell.right d i i le_rfl).obj
          (tupleProd Φ le_rfl (TupleCell.unit B₀ W i) (TupleCell.unit B₁ W i))),
      c = aY.c le_rfl _ _ := ⟨_, rfl⟩
  have eP : (E.iso le_rfl _ _ _ _).hom ≫ π₂.prod.map le_rfl cX.hom cY.hom ≫
      (π₂.ν le_rfl (tupleProd Φ le_rfl (TupleCell.unit B₀ W i) (TupleCell.unit B₁ W i))).hom =
        ΨZ.map le_rfl (π₀.ν le_rfl _).hom (π₁.ν le_rfl _).hom ≫ (aZ.c le_rfl _ _).hom := by
    subst hcX hcY
    exact E.iso_pure le_rfl _ _
  have e₀ : (π₀.prod.unitIso i).hom ≫ π₀.prod.map le_rfl pX₀.hom pY₀.hom ≫
      (π₀.ν le_rfl (TupleCell.unit B₀ W i)).hom = (Z₀.ε i).hom := by
    subst hpX₀ hpY₀
    exact π₀.ν_unit i
  have e₁ : (π₁.prod.unitIso i).hom ≫ π₁.prod.map le_rfl pX₁.hom pY₁.hom ≫
      (π₁.ν le_rfl (TupleCell.unit B₁ W i)).hom = (Z₁.ε i).hom := by
    subst hpX₁ hpY₁
    exact π₁.ν_unit i
  have eC : (π₂.prod.unitIso i).hom ≫ π₂.prod.map le_rfl pX₂.hom pY₂.hom ≫
      (π₂.ν le_rfl (TupleCell.unit B₂ W i)).hom = (Z₂.ε i).hom := by
    subst hpX₂ hpY₂
    exact π₂.ν_unit i
  have eX : (ΨX.unitIso i).hom ≫ ΨX.map le_rfl pX₀.hom pX₁.hom ≫ cX.hom =
      pX₂.hom ≫ (X₂.pure i i le_rfl).map
        ((TupleCell.left d i i le_rfl).map (tupleUnit W Φ i).hom) := by
    subst hpX₀ hpX₁ hpX₂ hcX
    exact aX.c_unit i
  have eY : (ΨY.unitIso i).hom ≫ ΨY.map le_rfl pY₀.hom pY₁.hom ≫ cY.hom =
      pY₂.hom ≫ (Y₂.pure i i le_rfl).map
        ((TupleCell.right d i i le_rfl).map (tupleUnit W Φ i).hom) := by
    subst hpY₀ hpY₁ hpY₂ hcY
    exact aY.c_unit i
  let O := π₂.prod.mapIso le_rfl (ΨX.mapIso _ pX₀ pX₁) (ΨY.mapIso _ pY₀ pY₁) ≪≫
    π₂.prod.mapIso le_rfl cX cY ≪≫
    π₂.ν le_rfl (tupleProd Φ le_rfl (TupleCell.unit B₀ W i) (TupleCell.unit B₁ W i))
  refine (cancel_mono O.hom).1 ?_
  simp only [O, Iso.trans_hom, CollageProduct.mapIso_hom, Category.assoc]
  rw [← reassoc_of% E.iso_naturality, eP, CollageProduct.map_comp_assoc,
    CollageProduct.map_comp_assoc, Category.assoc, Category.assoc, e₀, e₁, aZ.c_unit]
  conv_rhs => rw [CollageProduct.map_comp_assoc, CollageProduct.map_comp_assoc, Category.assoc,
    Category.assoc, eX, eY, ← CollageProduct.map_comp_assoc, π₂.ν_naturality, reassoc_of% eC]

/-- The square of an exchange. -/
def square : ProductSquare ΨX ΨY ΨZ π₀.prod π₁.prod π₂.prod where
  iso := E.iso
  iso_naturality := E.iso_naturality
  iso_comp := E.iso_comp
  iso_unit := E.iso_unit

end PairingExchange

end BraidedDualizability.BrTensModel

end
