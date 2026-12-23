import Canon.PrTensor.Presentation.Proofs.Model.CollageSpan
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.Quadrifunctor

/-!
# Products of spans given on pure cells

Bifunctors of the cells of two spans into those of a third one which carry pure cells to the pure
cells of componentwise products are products of collages in exactly one way: the exchange with
composition is componentwise on pure cells, extends from there, and is coherent because pure
cells span.

## Main definitions

* `BraidedDualizability.BrTensModel.PureMul`: such bifunctors.
* `BraidedDualizability.BrTensModel.PureMul.product`: the product of collages they make.

## Main results

* `BraidedDualizability.BrTensModel.PureMul.interchange_pure`, `PureMul.unitIso_pure`: the
  exchange and the product of units on pure cells.
* `BraidedDualizability.BrTensModel.PureMul.interchange_ext`: natural exchanges agreeing on pure
  cells are equal.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

/-- Four squares next to each other. -/
private theorem paste {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : C}
    {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {a₃ : x₂ ⟶ x₃} {a₄ : x₃ ⟶ x₄} {b₁ : y₀ ⟶ y₁} {b₂ : y₁ ⟶ y₂}
    {b₃ : y₂ ⟶ y₃} {b₄ : y₃ ⟶ y₄} {t₀ : x₀ ⟶ y₀} {t₁ : x₁ ⟶ y₁} {t₂ : x₂ ⟶ y₂} {t₃ : x₃ ⟶ y₃}
    {t₄ : x₄ ⟶ y₄} (e₁ : a₁ ≫ t₁ = t₀ ≫ b₁) (e₂ : a₂ ≫ t₂ = t₁ ≫ b₂) (e₃ : a₃ ≫ t₃ = t₂ ≫ b₃)
    (e₄ : a₄ ≫ t₄ = t₃ ≫ b₄) :
    a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ t₄ = t₀ ≫ b₁ ≫ b₂ ≫ b₃ ≫ b₄ := by
  rw [e₄, reassoc_of% e₃, reassoc_of% e₂, reassoc_of% e₁]

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P]
  {B₁ B₂ B₃ : Fin m → Collage k P} {S : Fin m → Bool}
  (Φ : ∀ a, CollageProduct (B₁ a) (B₂ a) (B₃ a))

/-- The componentwise product of two tuples. -/
abbrev tupleProd {i j : P} (h : i ≤ j) (x : TupleCell B₁ S i j h) (y : TupleCell B₂ S i j h) :
    TupleCell B₃ S i j h :=
  fun s ↦ (Φ s.1).obj h (x s) (y s)

/-- The componentwise product of two morphisms of tuples. -/
abbrev tupleProdHom {i j : P} (h : i ≤ j) {x x' : TupleCell B₁ S i j h} (f : x ⟶ x')
    {y y' : TupleCell B₂ S i j h} (g : y ⟶ y') : tupleProd Φ h x y ⟶ tupleProd Φ h x' y' :=
  fun s ↦ (Φ s.1).map h (f s) (g s)

/-- The componentwise exchange. -/
def tupleInterchange {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B₁ S i j h)
    (y : TupleCell B₂ S i j h) (x' : TupleCell B₁ S j l h') (y' : TupleCell B₂ S j l h') :
    TupleCell.mul h h' (tupleProd Φ h x y) (tupleProd Φ h' x' y') ≅
      tupleProd Φ (h.trans h') (TupleCell.mul h h' x x') (TupleCell.mul h h' y y') :=
  Pi.isoMk fun s ↦ (Φ s.1).interchange h h' (x s) (y s) (x' s) (y' s)

variable (S) in
/-- The componentwise product of units. -/
def tupleUnit (i : P) :
    TupleCell.unit B₃ S i ≅ tupleProd Φ le_rfl (TupleCell.unit B₁ S i) (TupleCell.unit B₂ S i) :=
  Pi.isoMk fun s ↦ (Φ s.1).unitIso i

/-- Bifunctors of the cells of two spans into those of a third, whose values on pure cells are
the pure cells of componentwise products. -/
structure PureMul (X₁ : CollageSpan B₁ S) (X₂ : CollageSpan B₂ S) (X₃ : CollageSpan B₃ S) where
  /-- The bifunctor on cells. -/
  functor : ∀ (i j : P) (h : i ≤ j),
    X₁.collage.Cell i j h ⥤ X₂.collage.Cell i j h ⥤ X₃.collage.Cell i j h
  /-- It is cocontinuous linear in the second variable. -/
  cocontinuous_left : ∀ i j h X, IsCocontinuousLinear k ((functor i j h).obj X)
  /-- It is cocontinuous linear in the first variable. -/
  cocontinuous_right : ∀ i j h Y, IsCocontinuousLinear k ((functor i j h).flip.obj Y)
  /-- Products of pure cells are pure. -/
  ν : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B₁ S i j h) (y : TupleCell B₂ S i j h),
    ((functor i j h).obj ((X₁.pure i j h).obj x)).obj ((X₂.pure i j h).obj y) ≅
      (X₃.pure i j h).obj (tupleProd Φ h x y)
  /-- The comparison is natural. -/
  ν_naturality : ∀ {i j : P} (h : i ≤ j) {x x' : TupleCell B₁ S i j h} (f : x ⟶ x')
    {y y' : TupleCell B₂ S i j h} (g : y ⟶ y'),
    TensModel.bimap (functor i j h) ((X₁.pure i j h).map f) ((X₂.pure i j h).map g) ≫
        (ν h x' y').hom =
      (ν h x y).hom ≫ (X₃.pure i j h).map (tupleProdHom Φ h f g)

namespace PureMul

variable {Φ} {X₁ : CollageSpan B₁ S} {X₂ : CollageSpan B₂ S} {X₃ : CollageSpan B₃ S}
  (M : PureMul Φ X₁ X₂ X₃) {i j l : P}

/-- The product of two cells. -/
abbrev obj {i j : P} (h : i ≤ j) (X : X₁.collage.Cell i j h) (Y : X₂.collage.Cell i j h) :
    X₃.collage.Cell i j h :=
  ((M.functor i j h).obj X).obj Y

/-- The product of two morphisms of cells. -/
abbrev map {i j : P} (h : i ≤ j) {X X' : X₁.collage.Cell i j h} (f : X ⟶ X')
    {Y Y' : X₂.collage.Cell i j h} (g : Y ⟶ Y') : M.obj h X Y ⟶ M.obj h X' Y' :=
  TensModel.bimap (M.functor i j h) f g

theorem map_id {i j : P} (h : i ≤ j) (X : X₁.collage.Cell i j h) (Y : X₂.collage.Cell i j h) :
    M.map h (𝟙 X) (𝟙 Y) = 𝟙 (M.obj h X Y) :=
  TensModel.bimap_id _ X Y

@[reassoc]
theorem map_comp {i j : P} (h : i ≤ j) {X X' X'' : X₁.collage.Cell i j h} (f : X ⟶ X')
    (f' : X' ⟶ X'') {Y Y' Y'' : X₂.collage.Cell i j h} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    M.map h f g ≫ M.map h f' g' = M.map h (f ≫ f') (g ≫ g') :=
  TensModel.bimap_comp _ f f' g g'

theorem exists_interchange (h : i ≤ j) (h' : j ≤ l) :
    ∃ θ : ∀ X Y X' Y', X₃.collage.mul h h' (M.obj h X Y) (M.obj h' X' Y') ≅
        M.obj (h.trans h') (X₁.collage.mul h h' X X') (X₂.collage.mul h h' Y Y'),
      (∀ {X₀ X} (f : X₀ ⟶ X) {Y₀ Y} (g : Y₀ ⟶ Y) {X₀' X'} (f' : X₀' ⟶ X')
          {Y₀' Y'} (g' : Y₀' ⟶ Y'),
        X₃.collage.mulHom h h' (M.map h f g) (M.map h' f' g') ≫ (θ X Y X' Y').hom =
          (θ X₀ Y₀ X₀' Y₀').hom ≫
            M.map (h.trans h') (X₁.collage.mulHom h h' f f') (X₂.collage.mulHom h h' g g')) ∧
      ∀ x y x' y', (θ _ _ _ _).hom ≫
          M.map (h.trans h') (X₁.μ h h' x x').hom (X₂.μ h h' y y').hom ≫
            (M.ν (h.trans h') (TupleCell.mul h h' x x') (TupleCell.mul h h' y y')).hom =
        X₃.collage.mulHom h h' (M.ν h x y).hom (M.ν h' x' y').hom ≫
          (X₃.μ h h' _ _).hom ≫
            (X₃.pure i l (h.trans h')).map (tupleInterchange Φ h h' x y x' y').hom := by
  let T := M.functor i j h ⋙ (Functor.whiskeringRight _ _ _).obj
    (bifunctorComp₂₃ (X₃.collage.comp h h') (M.functor j l h'))
  let T' := (X₁.collage.comp h h' ⋙
      (Functor.whiskeringRight _ _ _).obj (M.functor i l (h.trans h'))) ⋙
    ((X₂.collage.comp h h' ⋙ Functor.whiskeringLeft _ _ _) ⋙
      Functor.whiskeringRight (X₁.collage.Cell j l h') _ _).flip
  let R : ∀ x x' y y', M.obj (h.trans h')
      (X₁.collage.mul h h' ((X₁.pure i j h).obj x) ((X₁.pure j l h').obj x'))
      (X₂.collage.mul h h' ((X₂.pure i j h).obj y) ((X₂.pure j l h').obj y')) ≅
        (X₃.pure i l (h.trans h')).obj
          (tupleProd Φ (h.trans h') (TupleCell.mul h h' x x') (TupleCell.mul h h' y y')) :=
    fun x x' y y' ↦ ((M.functor i l (h.trans h')).mapIso (X₁.μ h h' x x')).app _ ≪≫
      ((M.functor i l (h.trans h')).obj _).mapIso (X₂.μ h h' y y') ≪≫ M.ν _ _ _
  have hR : ∀ x x' y y', (R x x' y y').hom = M.map (h.trans h') (X₁.μ h h' x x').hom
      (X₂.μ h h' y y').hom ≫ (M.ν (h.trans h') _ _).hom := fun x x' y y' ↦ by
    simp [R, PureMul.map, TensModel.bimap]
  let φ : ∀ x y x' y', X₃.collage.mul h h'
      (M.obj h ((X₁.pure i j h).obj x) ((X₂.pure i j h).obj y))
      (M.obj h' ((X₁.pure j l h').obj x') ((X₂.pure j l h').obj y')) ≅
        M.obj (h.trans h')
          (X₁.collage.mul h h' ((X₁.pure i j h).obj x) ((X₁.pure j l h').obj x'))
          (X₂.collage.mul h h' ((X₂.pure i j h).obj y) ((X₂.pure j l h').obj y')) :=
    fun x y x' y' ↦
    X₃.collage.mulIso h h' (M.ν h x y) (M.ν h' x' y') ≪≫ X₃.μ h h' _ _ ≪≫
      (X₃.pure i l (h.trans h')).mapIso (tupleInterchange Φ h h' x y x' y') ≪≫
        (R x x' y y').symm
  have hφ : ∀ x y x' y', (φ x y x' y').hom ≫ (R x x' y y').hom =
      X₃.collage.mulHom h h' (M.ν h x y).hom (M.ν h' x' y').hom ≫ (X₃.μ h h' _ _).hom ≫
        (X₃.pure i l (h.trans h')).map (tupleInterchange Φ h h' x y x' y').hom :=
    fun x y x' y' ↦ by simp [φ, Collage.mulIso_hom]
  have n : ∀ {x₀ x} (f : x₀ ⟶ x) {y₀ y} (g : y₀ ⟶ y) {x₀' x'} (f' : x₀' ⟶ x')
      {y₀' y'} (g' : y₀' ⟶ y'),
      X₃.collage.mulHom h h' (M.map h ((X₁.pure i j h).map f) ((X₂.pure i j h).map g))
          (M.map h' ((X₁.pure j l h').map f') ((X₂.pure j l h').map g')) ≫ (φ x y x' y').hom =
        (φ x₀ y₀ x₀' y₀').hom ≫ M.map (h.trans h')
          (X₁.collage.mulHom h h' ((X₁.pure i j h).map f) ((X₁.pure j l h').map f'))
          (X₂.collage.mulHom h h' ((X₂.pure i j h).map g) ((X₂.pure j l h').map g')) := by
    intro x₀ x f y₀ y g x₀' x' f' y₀' y' g'
    refine (cancel_mono (R x x' y y').hom).1 ?_
    have e : TupleCell.mulHom h h' (tupleProdHom Φ h f g) (tupleProdHom Φ h' f' g') ≫
        (tupleInterchange Φ h h' x y x' y').hom =
      (tupleInterchange Φ h h' x₀ y₀ x₀' y₀').hom ≫ tupleProdHom Φ (h.trans h')
        (TupleCell.mulHom h h' f f') (TupleCell.mulHom h h' g g') :=
      funext fun s ↦ (Φ s.1).interchange_naturality h h' (f s) (g s) (f' s) (g' s)
    rw [Category.assoc, hφ, Category.assoc, hR, M.map_comp_assoc, X₁.μ_naturality,
      X₂.μ_naturality, ← M.map_comp_assoc, M.ν_naturality, ← reassoc_of% hR, reassoc_of% hφ,
      Collage.mulHom_comp_assoc, M.ν_naturality, M.ν_naturality, ← Collage.mulHom_comp_assoc,
      reassoc_of% X₃.μ_naturality, ← Functor.map_comp, e, Functor.map_comp]
  obtain ⟨η, hη⟩ := (X₁.isTransformationBase i j h).exists_quadrifunctorIso
    (X₂.isTransformationBase i j h) (X₁.isTransformationBase j l h')
    (X₂.isTransformationBase j l h') (T := T) (T' := T')
    (fun A ↦
      { first := fun C D ↦ (M.cocontinuous_left i j h A).comp
          (X₃.collage.cocontinuous_right h h' _)
        second := fun B D ↦ (M.cocontinuous_right j l h' D).comp
          (X₃.collage.cocontinuous_left h h' _)
        third := fun B C ↦ (M.cocontinuous_left j l h' C).comp
          (X₃.collage.cocontinuous_left h h' _) })
    (fun A ↦
      { first := fun C D ↦ (X₂.collage.cocontinuous_right h h' D).comp
          (M.cocontinuous_left i l _ _)
        second := fun B D ↦ (X₁.collage.cocontinuous_left h h' A).comp
          (M.cocontinuous_right i l _ _)
        third := fun B C ↦ (X₂.collage.cocontinuous_left h h' B).comp
          (M.cocontinuous_left i l _ _) })
    (fun B C D ↦ (M.cocontinuous_right i j h B).comp (X₃.collage.cocontinuous_right h h' _))
    (fun B C D ↦ (X₁.collage.cocontinuous_right h h' C).comp (M.cocontinuous_right i l _ _))
    φ
    (fun f y x' y' ↦ by
      have := n f (𝟙 y) (𝟙 x') (𝟙 y')
      simp [PureMul.map, TensModel.bimap, Collage.mulHom, Collage.mulRight, Collage.mulLeft] at this
      exact this)
    (fun x _ _ g x' y' ↦ by
      have := n (𝟙 x) g (𝟙 x') (𝟙 y')
      simp [PureMul.map, TensModel.bimap, Collage.mulHom, Collage.mulRight, Collage.mulLeft] at this
      exact this)
    (fun x y _ _ f' y' ↦ by
      have := n (𝟙 x) (𝟙 y) f' (𝟙 y')
      simp [PureMul.map, TensModel.bimap, Collage.mulHom, Collage.mulRight, Collage.mulLeft] at this
      exact this)
    (fun x y x' _ _ g' ↦ by
      have := n (𝟙 x) (𝟙 y) (𝟙 x') g'
      simp [PureMul.map, TensModel.bimap, Collage.mulHom, Collage.mulRight, Collage.mulLeft] at this
      exact this)
  refine ⟨fun X Y X' Y' ↦ (((η.app X).app Y).app X').app Y', ?_, fun x y x' y' ↦ ?_⟩
  · intro X₀ X f Y₀ Y g X₀' X' f' Y₀' Y' g'
    have n₁ : ((X₃.collage.comp h h').map (((M.functor i j h).map f).app Y₀)).app
          (M.obj h' X₀' Y₀') ≫ (((η.hom.app X).app Y₀).app X₀').app Y₀' =
        (((η.hom.app X₀).app Y₀).app X₀').app Y₀' ≫ ((M.functor i l (h.trans h')).map
          (((X₁.collage.comp h h').map f).app X₀')).app (X₂.collage.mul h h' Y₀ Y₀') :=
      congr_app (congr_app (congr_app (η.hom.naturality f) Y₀) X₀') Y₀'
    have n₂ : ((X₃.collage.comp h h').map (((M.functor i j h).obj X).map g)).app
          (M.obj h' X₀' Y₀') ≫ (((η.hom.app X).app Y).app X₀').app Y₀' =
        (((η.hom.app X).app Y₀).app X₀').app Y₀' ≫ ((M.functor i l (h.trans h')).obj
          (X₁.collage.mul h h' X X₀')).map (((X₂.collage.comp h h').map g).app Y₀') :=
      congr_app (congr_app ((η.hom.app X).naturality g) X₀') Y₀'
    have n₃ : ((X₃.collage.comp h h').obj (M.obj h X Y)).map
          (((M.functor j l h').map f').app Y₀') ≫ (((η.hom.app X).app Y).app X').app Y₀' =
        (((η.hom.app X).app Y).app X₀').app Y₀' ≫ ((M.functor i l (h.trans h')).map
          (((X₁.collage.comp h h').obj X).map f')).app (X₂.collage.mul h h' Y Y₀') :=
      congr_app (((η.hom.app X).app Y).naturality f') Y₀'
    have n₄ : ((X₃.collage.comp h h').obj (M.obj h X Y)).map
          (((M.functor j l h').obj X').map g') ≫ (((η.hom.app X).app Y).app X').app Y' =
        (((η.hom.app X).app Y).app X').app Y₀' ≫ ((M.functor i l (h.trans h')).obj
          (X₁.collage.mul h h' X X')).map (((X₂.collage.comp h h').obj Y).map g') :=
      (((η.hom.app X).app Y).app X').naturality g'
    simp only [PureMul.map, TensModel.bimap, Collage.mulHom, Collage.mulRight, Collage.mulLeft,
      Functor.map_comp, NatTrans.comp_app, Category.assoc]
    refine (paste n₁ n₂ n₃ n₄).trans ?_
    simp
  · rw [← hR]
    exact (congrArg (· ≫ _) (hη x y x' y')).trans (hφ x y x' y')

/-- The exchange of the bifunctors with composition. -/
def interchange (h : i ≤ j) (h' : j ≤ l) (X : X₁.collage.Cell i j h)
    (Y : X₂.collage.Cell i j h) (X' : X₁.collage.Cell j l h') (Y' : X₂.collage.Cell j l h') :
    X₃.collage.mul h h' (M.obj h X Y) (M.obj h' X' Y') ≅
      M.obj (h.trans h') (X₁.collage.mul h h' X X') (X₂.collage.mul h h' Y Y') :=
  (M.exists_interchange h h').choose X Y X' Y'

/-- The exchange is natural. -/
theorem interchange_naturality (h : i ≤ j) (h' : j ≤ l) {X₀ X : X₁.collage.Cell i j h}
    (f : X₀ ⟶ X) {Y₀ Y : X₂.collage.Cell i j h} (g : Y₀ ⟶ Y)
    {X₀' X' : X₁.collage.Cell j l h'} (f' : X₀' ⟶ X') {Y₀' Y' : X₂.collage.Cell j l h'}
    (g' : Y₀' ⟶ Y') :
    X₃.collage.mulHom h h' (M.map h f g) (M.map h' f' g') ≫
        (M.interchange h h' X Y X' Y').hom =
      (M.interchange h h' X₀ Y₀ X₀' Y₀').hom ≫
        M.map (h.trans h') (X₁.collage.mulHom h h' f f') (X₂.collage.mulHom h h' g g') :=
  (M.exists_interchange h h').choose_spec.1 f g f' g'

/-- The exchange is componentwise on pure cells. -/
theorem interchange_pure (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B₁ S i j h)
    (y : TupleCell B₂ S i j h) (x' : TupleCell B₁ S j l h') (y' : TupleCell B₂ S j l h') :
    (M.interchange h h' _ _ _ _).hom ≫
        M.map (h.trans h') (X₁.μ h h' x x').hom (X₂.μ h h' y y').hom ≫
          (M.ν (h.trans h') (TupleCell.mul h h' x x') (TupleCell.mul h h' y y')).hom =
      X₃.collage.mulHom h h' (M.ν h x y).hom (M.ν h' x' y').hom ≫ (X₃.μ h h' _ _).hom ≫
        (X₃.pure i l (h.trans h')).map (tupleInterchange Φ h h' x y x' y').hom :=
  (M.exists_interchange h h').choose_spec.2 x y x' y'

/-- Natural morphisms out of composites of products agree if they agree on pure cells. -/
theorem interchange_ext (h : i ≤ j) (h' : j ≤ l)
    {θ θ' : ∀ X Y X' Y', X₃.collage.mul h h' (M.obj h X Y) (M.obj h' X' Y') ⟶
      M.obj (h.trans h') (X₁.collage.mul h h' X X') (X₂.collage.mul h h' Y Y')}
    (n : ∀ {X₀ X} (f : X₀ ⟶ X) {Y₀ Y} (g : Y₀ ⟶ Y) {X₀' X'} (f' : X₀' ⟶ X')
        {Y₀' Y'} (g' : Y₀' ⟶ Y'),
      X₃.collage.mulHom h h' (M.map h f g) (M.map h' f' g') ≫ θ X Y X' Y' =
        θ X₀ Y₀ X₀' Y₀' ≫
          M.map (h.trans h') (X₁.collage.mulHom h h' f f') (X₂.collage.mulHom h h' g g'))
    (n' : ∀ {X₀ X} (f : X₀ ⟶ X) {Y₀ Y} (g : Y₀ ⟶ Y) {X₀' X'} (f' : X₀' ⟶ X')
        {Y₀' Y'} (g' : Y₀' ⟶ Y'),
      X₃.collage.mulHom h h' (M.map h f g) (M.map h' f' g') ≫ θ' X Y X' Y' =
        θ' X₀ Y₀ X₀' Y₀' ≫
          M.map (h.trans h') (X₁.collage.mulHom h h' f f') (X₂.collage.mulHom h h' g g'))
    (e : ∀ x y x' y', θ ((X₁.pure i j h).obj x) ((X₂.pure i j h).obj y)
        ((X₁.pure j l h').obj x') ((X₂.pure j l h').obj y') = θ' _ _ _ _)
    (X : X₁.collage.Cell i j h) (Y : X₂.collage.Cell i j h) (X' : X₁.collage.Cell j l h')
    (Y' : X₂.collage.Cell j l h') : θ X Y X' Y' = θ' X Y X' Y' := by
  refine (X₂.isSpanningBase j l h').hom_ext ((M.cocontinuous_left j l h' _).comp
    (X₃.collage.cocontinuous_left h h' _)) fun y' b' ↦ ?_
  refine (X₁.isSpanningBase j l h').hom_ext ((M.cocontinuous_right j l h' _).comp
    (X₃.collage.cocontinuous_left h h' _)) fun x' a' ↦ ?_
  refine (X₂.isSpanningBase i j h).hom_ext ((M.cocontinuous_left i j h _).comp
    (X₃.collage.cocontinuous_right h h' _)) fun y b ↦ ?_
  refine (X₁.isSpanningBase i j h).hom_ext ((M.cocontinuous_right i j h _).comp
    (X₃.collage.cocontinuous_right h h' _)) fun x a ↦ ?_
  have key : ∀ {O} (t : X₃.collage.mul h h' (M.obj h X Y) (M.obj h' X' Y') ⟶ O),
      X₃.collage.mulRight h h' (((M.functor i j h).map a).app ((X₂.pure i j h).obj y)) _ ≫
        X₃.collage.mulRight h h' (((M.functor i j h).obj X).map b) _ ≫
          X₃.collage.mulLeft h h' _
              (((M.functor j l h').map a').app ((X₂.pure j l h').obj y')) ≫
            X₃.collage.mulLeft h h' _ (((M.functor j l h').obj X').map b') ≫ t =
      X₃.collage.mulHom h h' (M.map h a b) (M.map h' a' b') ≫ t := fun t ↦ by
    simp [Collage.mulHom, PureMul.map, TensModel.bimap, Collage.mulRight_comp]
  refine (key _).trans (Eq.trans ?_ (key _).symm)
  rw [n, n', e]

/-- The product of units. -/
def unitIso (i : P) : X₃.collage.unit i ≅
    M.obj le_rfl (X₁.collage.unit i) (X₂.collage.unit i) :=
  X₃.ε i ≪≫ (X₃.pure i i le_rfl).mapIso (tupleUnit S Φ i) ≪≫ (M.ν le_rfl _ _).symm ≪≫
    (((M.functor i i le_rfl).mapIso (X₁.ε i)).app _ ≪≫
      ((M.functor i i le_rfl).obj _).mapIso (X₂.ε i)).symm

/-- The product of units is componentwise on pure cells. -/
theorem unitIso_pure (i : P) :
    (M.unitIso i).hom ≫ M.map le_rfl (X₁.ε i).hom (X₂.ε i).hom ≫
        (M.ν le_rfl (TupleCell.unit B₁ S i) (TupleCell.unit B₂ S i)).hom =
      (X₃.ε i).hom ≫ (X₃.pure i i le_rfl).map (tupleUnit S Φ i).hom := by
  simp [unitIso, PureMul.map, TensModel.bimap]

theorem interchange_assoc {p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : X₁.collage.Cell i j h) (Y : X₂.collage.Cell i j h) (X' : X₁.collage.Cell j l h')
    (Y' : X₂.collage.Cell j l h') (X'' : X₁.collage.Cell l p h'')
    (Y'' : X₂.collage.Cell l p h'') :
    X₃.collage.mulRight (h.trans h') h'' (M.interchange h h' X Y X' Y').hom
          (M.obj h'' X'' Y'') ≫
        (M.interchange (h.trans h') h'' _ _ X'' Y'').hom ≫
          M.map ((h.trans h').trans h'') (X₁.collage.assoc h h' h'' X X' X'').hom
            (X₂.collage.assoc h h' h'' Y Y' Y'').hom =
      (X₃.collage.assoc h h' h'' _ _ _).hom ≫
        X₃.collage.mulLeft h (h'.trans h'') (M.obj h X Y)
            (M.interchange h' h'' X' Y' X'' Y'').hom ≫
          (M.interchange h (h'.trans h'') X Y _ _).hom := by
  rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left]
  refine (X₂.isSpanningBase l p h'').hom_ext ((M.cocontinuous_left l p h'' _).comp
    (X₃.collage.cocontinuous_left (h.trans h') h'' _)) fun y'' b'' ↦ ?_
  refine (X₁.isSpanningBase l p h'').hom_ext ((M.cocontinuous_right l p h'' _).comp
    (X₃.collage.cocontinuous_left (h.trans h') h'' _)) fun x'' a'' ↦ ?_
  refine (X₂.isSpanningBase j l h').hom_ext (((M.cocontinuous_left j l h' _).comp
    (X₃.collage.cocontinuous_left h h' _)).comp
      (X₃.collage.cocontinuous_right (h.trans h') h'' _)) fun y' b' ↦ ?_
  refine (X₁.isSpanningBase j l h').hom_ext (((M.cocontinuous_right j l h' _).comp
    (X₃.collage.cocontinuous_left h h' _)).comp
      (X₃.collage.cocontinuous_right (h.trans h') h'' _)) fun x' a' ↦ ?_
  refine (X₂.isSpanningBase i j h).hom_ext (((M.cocontinuous_left i j h _).comp
    (X₃.collage.cocontinuous_right h h' _)).comp
      (X₃.collage.cocontinuous_right (h.trans h') h'' _)) fun y b ↦ ?_
  refine (X₁.isSpanningBase i j h).hom_ext (((M.cocontinuous_right i j h _).comp
    (X₃.collage.cocontinuous_right h h' _)).comp
      (X₃.collage.cocontinuous_right (h.trans h') h'' _)) fun x a ↦ ?_
  have key : ∀ {O} (t : X₃.collage.mul (h.trans h') h''
      (X₃.collage.mul h h' (M.obj h X Y) (M.obj h' X' Y')) (M.obj h'' X'' Y'') ⟶ O),
      X₃.collage.mulRight (h.trans h') h'' (X₃.collage.mulRight h h'
          (((M.functor i j h).map a).app ((X₂.pure i j h).obj y)) _) _ ≫
        X₃.collage.mulRight (h.trans h') h'' (X₃.collage.mulRight h h'
            (((M.functor i j h).obj X).map b) _) _ ≫
          X₃.collage.mulRight (h.trans h') h'' (X₃.collage.mulLeft h h' _
              (((M.functor j l h').map a').app ((X₂.pure j l h').obj y'))) _ ≫
            X₃.collage.mulRight (h.trans h') h'' (X₃.collage.mulLeft h h' _
                (((M.functor j l h').obj X').map b')) _ ≫
              X₃.collage.mulLeft (h.trans h') h'' _
                  (((M.functor l p h'').map a'').app ((X₂.pure l p h'').obj y'')) ≫
                X₃.collage.mulLeft (h.trans h') h'' _
                    (((M.functor l p h'').obj X'').map b'') ≫ t =
      X₃.collage.mulHom (h.trans h') h''
          (X₃.collage.mulHom h h' (M.map h a b) (M.map h' a' b')) (M.map h'' a'' b'') ≫ t :=
    fun t ↦ by simp [Collage.mulHom, PureMul.map, TensModel.bimap, Collage.mulRight_comp]
  refine (key _).trans (Eq.trans ?_ (key _).symm)
  conv_lhs => rw [Collage.mulHom_comp_assoc, M.interchange_naturality, Category.comp_id,
    ← Category.id_comp (M.map h'' a'' b''), ← Collage.mulHom_comp_assoc,
    reassoc_of% M.interchange_naturality (h.trans h') h'', M.map_comp,
    Collage.assoc_naturality, Collage.assoc_naturality, ← M.map_comp]
  conv_rhs => rw [Collage.assoc_naturality_assoc, Collage.mulHom_comp_assoc,
    M.interchange_naturality, Category.comp_id, ← Category.id_comp (M.map h a b),
    ← Collage.mulHom_comp_assoc, M.interchange_naturality]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  let q₁ := X₁.collage.mulIso h (h'.trans h'') (Iso.refl _) (X₁.μ h' h'' x' x'') ≪≫
    X₁.μ h (h'.trans h'') x (TupleCell.mul h' h'' x' x'')
  let q₂ := X₂.collage.mulIso h (h'.trans h'') (Iso.refl _) (X₂.μ h' h'' y' y'') ≪≫
    X₂.μ h (h'.trans h'') y (TupleCell.mul h' h'' y' y'')
  refine (cancel_mono (((M.functor i p _).mapIso q₁).app _ ≪≫
    ((M.functor i p _).obj _).mapIso q₂ ≪≫ M.ν _ _ _).hom).1 ?_
  have hq : (((M.functor i p _).mapIso q₁).app _ ≪≫
      ((M.functor i p _).obj _).mapIso q₂ ≪≫ M.ν _ _ _).hom =
      M.map _ (X₁.collage.mulHom h (h'.trans h'') (𝟙 _) (X₁.μ h' h'' x' x'').hom ≫
          (X₁.μ h (h'.trans h'') x (TupleCell.mul h' h'' x' x'')).hom)
        (X₂.collage.mulHom h (h'.trans h'') (𝟙 _) (X₂.μ h' h'' y' y'').hom ≫
          (X₂.μ h (h'.trans h'') y (TupleCell.mul h' h'' y' y'')).hom) ≫
        (M.ν _ _ _).hom := by
    simp [q₁, q₂, PureMul.map, TensModel.bimap, Collage.mulIso_hom]
  have e : TupleCell.mulHom (h.trans h') h'' (tupleInterchange Φ h h' x y x' y').hom (𝟙 _) ≫
      (tupleInterchange Φ (h.trans h') h'' _ _ x'' y'').hom ≫
        tupleProdHom Φ _ (TupleCell.assoc h h' h'' x x' x'').hom
          (TupleCell.assoc h h' h'' y y' y'').hom =
      (TupleCell.assoc h h' h'' _ _ _).hom ≫
        TupleCell.mulHom h (h'.trans h'') (𝟙 _) (tupleInterchange Φ h' h'' x' y' x'' y'').hom ≫
          (tupleInterchange Φ h (h'.trans h'') x y _ _).hom := funext fun s ↦ by
    have := (Φ s.1).interchange_assoc h h' h'' (x s) (y s) (x' s) (y' s) (x'' s) (y'' s)
    rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left] at this
    exact this
  have n₁ : ∀ {z₀ z} (f : z₀ ⟶ z),
      X₃.collage.mulHom (h.trans h') h'' ((X₃.pure i l (h.trans h')).map f)
          (𝟙 ((X₃.pure l p h'').obj (tupleProd Φ h'' x'' y''))) ≫ (X₃.μ _ _ _ _).hom =
        (X₃.μ _ _ _ _).hom ≫ (X₃.pure _ _ _).map (TupleCell.mulHom (h.trans h') h'' f (𝟙 _)) :=
    fun f ↦ by rw [← X₃.μ_naturality, CategoryTheory.Functor.map_id]
  have n₂ : ∀ {z₀ z} (f : z₀ ⟶ z),
      X₃.collage.mulHom h (h'.trans h'') (𝟙 ((X₃.pure i j h).obj (tupleProd Φ h x y)))
          ((X₃.pure j p (h'.trans h'')).map f) ≫ (X₃.μ _ _ _ _).hom =
        (X₃.μ _ _ _ _).hom ≫ (X₃.pure _ _ _).map (TupleCell.mulHom h (h'.trans h'') (𝟙 _) f) :=
    fun f ↦ by rw [← X₃.μ_naturality, CategoryTheory.Functor.map_id]
  rw [hq]
  simp only [Category.assoc]
  -- the left side, then the right side
  rw [M.map_comp_assoc, ← X₁.μ_assoc, ← X₂.μ_assoc, ← M.map_comp_assoc, ← M.map_comp_assoc,
    M.ν_naturality, ← reassoc_of% M.interchange_naturality (h.trans h') h'',
    reassoc_of% M.interchange_pure (h.trans h') h'', Collage.mulHom_comp_assoc,
    Collage.mulHom_comp_assoc, Category.id_comp, M.map_id, Category.id_comp, Category.assoc,
    M.interchange_pure h h']
  rw [← M.map_comp_assoc, ← reassoc_of% M.interchange_naturality h (h'.trans h''),
    M.interchange_pure h (h'.trans h''), Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc,
    M.map_id, Category.comp_id, Category.id_comp, Category.assoc,
    M.interchange_pure h' h'']
  have sl : ∀ {a b c d : X₃.collage.Cell i l (h.trans h')} {e e' : X₃.collage.Cell l p h''}
      (f : a ⟶ b) (g : b ⟶ c) (w : c ⟶ d) (v : e ⟶ e'),
      X₃.collage.mulHom (h.trans h') h'' (f ≫ g ≫ w) v =
        X₃.collage.mulHom _ _ f v ≫ X₃.collage.mulHom _ _ g (𝟙 e') ≫
          X₃.collage.mulHom _ _ w (𝟙 e') := fun f g w v ↦ by simp [Collage.mulHom_comp]
  have sr : ∀ {a b c d : X₃.collage.Cell j p (h'.trans h'')} {e e' : X₃.collage.Cell i j h}
      (f : a ⟶ b) (g : b ⟶ c) (w : c ⟶ d) (v : e ⟶ e'),
      X₃.collage.mulHom h (h'.trans h'') v (f ≫ g ≫ w) =
        X₃.collage.mulHom _ _ v f ≫ X₃.collage.mulHom _ _ (𝟙 e') g ≫
          X₃.collage.mulHom _ _ (𝟙 e') w := fun f g w v ↦ by simp [Collage.mulHom_comp]
  rw [sl, sr]
  simp only [Category.assoc]
  rw [reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    e, Functor.map_comp, reassoc_of% X₃.μ_assoc, ← Collage.assoc_naturality_assoc]

theorem interchange_lu (h : i ≤ j) (X : X₁.collage.Cell i j h) (Y : X₂.collage.Cell i j h) :
    X₃.collage.mulRight le_rfl h (M.unitIso i).hom (M.obj h X Y) ≫
        (M.interchange le_rfl h (X₁.collage.unit i) (X₂.collage.unit i) X Y).hom ≫
          M.map h (X₁.collage.lu h X).hom (X₂.collage.lu h Y).hom =
      (X₃.collage.lu h (M.obj h X Y)).hom := by
  rw [← Collage.mulHom_id_right]
  refine (X₂.isSpanningBase i j h).hom_ext ((M.cocontinuous_left i j h _).comp
    (X₃.collage.cocontinuous_left le_rfl h _)) fun y b ↦ ?_
  refine (X₁.isSpanningBase i j h).hom_ext ((M.cocontinuous_right i j h _).comp
    (X₃.collage.cocontinuous_left le_rfl h _)) fun x a ↦ ?_
  have key : ∀ {O} (t : X₃.collage.mul le_rfl h (X₃.collage.unit i) (M.obj h X Y) ⟶ O),
      X₃.collage.mulLeft le_rfl h _
          (((M.functor i j h).map a).app ((X₂.pure i j h).obj y)) ≫
        X₃.collage.mulLeft le_rfl h _ (((M.functor i j h).obj X).map b) ≫ t =
      X₃.collage.mulLeft le_rfl h _ (M.map h a b) ≫ t := fun t ↦ by
    simp [PureMul.map, TensModel.bimap]
  refine (key _).trans (Eq.trans ?_ (key _).symm)
  rw [Collage.lu_naturality, ← Collage.mulHom_id_left, Collage.mulHom_comp_assoc,
    Category.id_comp, Category.comp_id, ← Category.id_comp (M.map h a b),
    ← Category.comp_id (M.unitIso i).hom, ← Collage.mulHom_comp_assoc,
    ← M.map_id le_rfl, reassoc_of% M.interchange_naturality, M.map_comp,
    Collage.mulHom_id_left, Collage.mulHom_id_left, Collage.lu_naturality,
    Collage.lu_naturality, ← M.map_comp]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  refine (cancel_mono (M.ν h x y).hom).1 ?_
  simp only [Category.assoc]
  have e : TupleCell.mulHom le_rfl h (tupleUnit S Φ i).hom (𝟙 _) ≫
      (tupleInterchange Φ le_rfl h _ _ x y).hom ≫
        tupleProdHom Φ h (TupleCell.lu h x).hom (TupleCell.lu h y).hom =
      (TupleCell.lu h (tupleProd Φ h x y)).hom := funext fun s ↦ by
    have := (Φ s.1).interchange_lu h (x s) (y s)
    rw [← Collage.mulHom_id_right] at this
    exact this
  rw [← X₁.μ_lu, ← X₂.μ_lu, ← M.map_comp_assoc, ← M.map_comp_assoc, M.ν_naturality,
    ← reassoc_of% M.interchange_naturality, reassoc_of% M.interchange_pure,
    Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, M.map_id, Category.comp_id,
    Category.id_comp, Category.assoc, M.unitIso_pure,
    ← Category.id_comp (M.ν h x y).hom]
  rw [← Category.comp_id (𝟙 _ ≫ (M.ν h x y).hom), ← Collage.mulHom_comp_assoc]
  simp only [Category.id_comp]
  have n₁ : X₃.collage.mulHom le_rfl h ((X₃.pure i i le_rfl).map (tupleUnit S Φ i).hom)
      (𝟙 ((X₃.pure i j h).obj (tupleProd Φ h x y))) ≫ (X₃.μ _ _ _ _).hom =
      (X₃.μ _ _ _ _).hom ≫ (X₃.pure i j h).map
        (TupleCell.mulHom le_rfl h (tupleUnit S Φ i).hom (𝟙 _)) := by
    rw [← X₃.μ_naturality, CategoryTheory.Functor.map_id]
  rw [reassoc_of% n₁, ← Functor.map_comp, ← Functor.map_comp, e,
    ← Category.id_comp (X₃.ε i).hom, ← Category.comp_id (M.ν h x y).hom,
    ← Collage.mulHom_comp_assoc, X₃.μ_lu, Collage.mulHom_id_left, Collage.lu_naturality]
  simp only [Category.comp_id]

theorem interchange_ru (h : i ≤ j) (X : X₁.collage.Cell i j h) (Y : X₂.collage.Cell i j h) :
    X₃.collage.mulLeft h le_rfl (M.obj h X Y) (M.unitIso j).hom ≫
        (M.interchange h le_rfl X Y (X₁.collage.unit j) (X₂.collage.unit j)).hom ≫
          M.map h (X₁.collage.ru h X).hom (X₂.collage.ru h Y).hom =
      (X₃.collage.ru h (M.obj h X Y)).hom := by
  rw [← Collage.mulHom_id_left]
  refine (X₂.isSpanningBase i j h).hom_ext ((M.cocontinuous_left i j h _).comp
    (X₃.collage.cocontinuous_right h le_rfl _)) fun y b ↦ ?_
  refine (X₁.isSpanningBase i j h).hom_ext ((M.cocontinuous_right i j h _).comp
    (X₃.collage.cocontinuous_right h le_rfl _)) fun x a ↦ ?_
  have key : ∀ {O} (t : X₃.collage.mul h le_rfl (M.obj h X Y) (X₃.collage.unit j) ⟶ O),
      X₃.collage.mulRight h le_rfl
          (((M.functor i j h).map a).app ((X₂.pure i j h).obj y)) _ ≫
        X₃.collage.mulRight h le_rfl (((M.functor i j h).obj X).map b) _ ≫ t =
      X₃.collage.mulRight h le_rfl (M.map h a b) _ ≫ t := fun t ↦ by
    simp [PureMul.map, TensModel.bimap, Collage.mulRight_comp]
  refine (key _).trans (Eq.trans ?_ (key _).symm)
  rw [Collage.ru_naturality, ← Collage.mulHom_id_right, Collage.mulHom_comp_assoc,
    Category.id_comp, Category.comp_id, ← Category.id_comp (M.map h a b),
    ← Category.comp_id (M.unitIso j).hom, ← Collage.mulHom_comp_assoc,
    ← M.map_id le_rfl, reassoc_of% M.interchange_naturality, M.map_comp,
    Collage.mulHom_id_right, Collage.mulHom_id_right, Collage.ru_naturality,
    Collage.ru_naturality, ← M.map_comp]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  refine (cancel_mono (M.ν h x y).hom).1 ?_
  simp only [Category.assoc]
  have e : TupleCell.mulHom h le_rfl (𝟙 _) (tupleUnit S Φ j).hom ≫
      (tupleInterchange Φ h le_rfl x y _ _).hom ≫
        tupleProdHom Φ h (TupleCell.ru h x).hom (TupleCell.ru h y).hom =
      (TupleCell.ru h (tupleProd Φ h x y)).hom := funext fun s ↦ by
    have := (Φ s.1).interchange_ru h (x s) (y s)
    rw [← Collage.mulHom_id_left] at this
    exact this
  rw [← X₁.μ_ru, ← X₂.μ_ru, ← M.map_comp_assoc, ← M.map_comp_assoc, M.ν_naturality,
    ← reassoc_of% M.interchange_naturality, reassoc_of% M.interchange_pure,
    Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, M.map_id, Category.comp_id,
    Category.id_comp, Category.assoc, M.unitIso_pure,
    ← Category.id_comp (M.ν h x y).hom]
  rw [← Category.comp_id (𝟙 _ ≫ (M.ν h x y).hom), ← Collage.mulHom_comp_assoc]
  simp only [Category.id_comp]
  have n₁ : X₃.collage.mulHom h le_rfl (𝟙 ((X₃.pure i j h).obj (tupleProd Φ h x y)))
      ((X₃.pure j j le_rfl).map (tupleUnit S Φ j).hom) ≫ (X₃.μ _ _ _ _).hom =
      (X₃.μ _ _ _ _).hom ≫ (X₃.pure i j h).map
        (TupleCell.mulHom h le_rfl (𝟙 _) (tupleUnit S Φ j).hom) := by
    rw [← X₃.μ_naturality, CategoryTheory.Functor.map_id]
  rw [reassoc_of% n₁, ← Functor.map_comp, ← Functor.map_comp, e,
    ← Category.id_comp (X₃.ε j).hom, ← Category.comp_id (M.ν h x y).hom,
    ← Collage.mulHom_comp_assoc, X₃.μ_ru, Collage.mulHom_id_right, Collage.ru_naturality]
  simp only [Category.comp_id]

/-- The product of collages made by the bifunctors. -/
def product : CollageProduct X₁.collage X₂.collage X₃.collage where
  functor := M.functor
  cocontinuous_left := M.cocontinuous_left
  cocontinuous_right := M.cocontinuous_right
  interchange h h' := M.interchange h h'
  unitIso := M.unitIso
  interchange_naturality h h' _ _ f _ _ g _ _ f' _ _ g' := M.interchange_naturality h h' f g f' g'
  interchange_assoc h h' h'' := M.interchange_assoc h h' h''
  interchange_lu h := M.interchange_lu h
  interchange_ru h := M.interchange_ru h

end PureMul

end BraidedDualizability.BrTensModel

end
