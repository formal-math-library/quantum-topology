import Canon.PrTensor.Central
import Canon.PrTensor.Presentation.Proofs.Model.CollageBundled
import Canon.PrTensor.Presentation.Proofs.Model4.Core.Plane
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The monoidal categories of a plane over a point of `Q`

Over a point `q` of `Q` every box of a plane is a monoidal category for composition along `Q`, and
composition along `P` is a monoidal functor of two variables, with tensorator the inverse of the
interchange. The unit along `P` is the unit along `Q`, so composition with it is monoidally
isomorphic to the identity.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.pointMonoidal`: the tensor structure on a box.
* `BraidedDualizability.BrTensModel.Plane.compPair`: composition along `P`, a monoidal functor.
* `BraidedDualizability.BrTensModel.Plane.unitCompIso`: composition with the unit on the left.
* `BraidedDualizability.BrTensModel.Plane.compUnitIso`: composition with the unit on the right.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

universe u

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] (A : Plane k P Q) (q : Q)

/-- The category of a box over a point, monoidal for composition along `Q`. -/
@[implicit_reducible]
def pointMonoidal (i j : P) (h : i ≤ j) : MonoidalCategory (A.Cell i j h q q le_rfl) :=
  (A.col i j h).monoidal q

attribute [local instance] pointMonoidal

private theorem isIso_mkHom {C D : Type*} [Category C] [Category D] {a a' : C} {b b' : D}
    (f : a ⟶ a') (g : b ⟶ b') [IsIso f] [IsIso g] : IsIso (Prod.mkHom f g) :=
  (isIso_prod_iff C D).2 ⟨‹_›, ‹_›⟩

theorem map_id_right {i j : P} (h : i ≤ j) {X X' : A.Cell i j h q q le_rfl} (f : X ⟶ X')
    (Y : A.Cell i j h q q le_rfl) :
    (A.vprod le_rfl le_rfl).map h f (𝟙 Y) = f ▷ Y := by
  change _ ≫ _ = _
  simp
  rfl

theorem map_id_left {i j : P} (h : i ≤ j) (X : A.Cell i j h q q le_rfl)
    {Y Y' : A.Cell i j h q q le_rfl} (g : Y ⟶ Y') :
    (A.vprod le_rfl le_rfl).map h (𝟙 X) g = X ◁ g := by
  change _ ≫ _ = _
  simp
  rfl

/-- Composition along `P` of pairs of objects of boxes over one point of `Q`. -/
abbrev compPair {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    A.Cell i j h q q le_rfl × A.Cell j l h' q q le_rfl ⥤
      A.Cell i l (h.trans h') q q le_rfl :=
  Functor.uncurry.obj ((A.row q q le_rfl).comp h h')

/-- The interchange, as the comparison of composition along `P` with tensor products. -/
def compμ {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X Y : A.Cell i j h q q le_rfl × A.Cell j l h' q q le_rfl) :
    (A.compPair q h h').obj X ⊗ (A.compPair q h h').obj Y ≅ (A.compPair q h h').obj (X ⊗ Y) :=
  ((A.vprod le_rfl le_rfl).interchange h h' X.1 Y.1 X.2 Y.2).symm

/-- The comparison of composition along `P` with the units along `Q`. -/
def compε {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    𝟙_ (A.Cell i l (h.trans h') q q le_rfl) ≅
      (A.compPair q h h').obj (𝟙_ (A.Cell i j h q q le_rfl × A.Cell j l h' q q le_rfl)) :=
  ((A.vpoint q).compIso h h').symm

/-- Composition along `P` commutes with composition along `Q` on pairs of morphisms. -/
theorem compμ_naturality {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X X' Y Y' : A.Cell i j h q q le_rfl × A.Cell j l h' q q le_rfl} (f : X ⟶ X') (g : Y ⟶ Y') :
    (A.compPair q h h').map (f ⊗ₘ g) ≫ (A.compμ q h h' X' Y').inv =
      (A.compμ q h h' X Y).inv ≫ ((A.compPair q h h').map f ⊗ₘ (A.compPair q h h').map g) :=
  (A.vprod le_rfl le_rfl).interchange_naturality h h' f.1 g.1 f.2 g.2

theorem compμ_assoc {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X Y Z : A.Cell i j h q q le_rfl × A.Cell j l h' q q le_rfl) :
    (A.compμ q h h' (X ⊗ Y) Z).inv ≫
        (A.compμ q h h' X Y).inv ▷ (A.compPair q h h').obj Z ≫
          (α_ ((A.compPair q h h').obj X) ((A.compPair q h h').obj Y)
            ((A.compPair q h h').obj Z)).hom =
      (A.compPair q h h').map (α_ X Y Z).hom ≫ (A.compμ q h h' X (Y ⊗ Z)).inv ≫
        (A.compPair q h h').obj X ◁ (A.compμ q h h' Y Z).inv := by
  have t := A.vassoc_comp le_rfl le_rfl le_rfl h h' X.1 Y.1 Z.1 X.2 Y.2 Z.2
  rw [map_id_right, map_id_left] at t
  exact t

theorem compμ_lu {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : A.Cell i j h q q le_rfl × A.Cell j l h' q q le_rfl) :
    (A.compμ q h h' (𝟙_ _) X).inv ≫ (A.compε q h h').inv ▷ (A.compPair q h h').obj X ≫
        (λ_ ((A.compPair q h h').obj X)).hom =
      (A.compPair q h h').map (λ_ X).hom := by
  have t := A.vleftUnitor_comp (le_refl q) h h' X.1 X.2
  rw [map_id_right] at t
  exact t

theorem compμ_ru {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : A.Cell i j h q q le_rfl × A.Cell j l h' q q le_rfl) :
    (A.compμ q h h' X (𝟙_ _)).inv ≫ (A.compPair q h h').obj X ◁ (A.compε q h h').inv ≫
        (ρ_ ((A.compPair q h h').obj X)).hom =
      (A.compPair q h h').map (ρ_ X).hom := by
  have t := A.vrightUnitor_comp (le_refl q) h h' X.1 X.2
  rw [map_id_left] at t
  exact t

/-- The monoidal structure of composition along `P`. -/
@[implicit_reducible]
def compPairCore {i j l : P} (h : i ≤ j) (h' : j ≤ l) : (A.compPair q h h').CoreMonoidal where
  εIso := A.compε q h h'
  μIso := A.compμ q h h'
  μIso_hom_natural_left {X Y} f Z := by
    rw [← cancel_mono (A.compμ q h h' Y Z).inv,
      Category.assoc, Category.assoc, ← tensorHom_id f Z, compμ_naturality]
    simp
  μIso_hom_natural_right {X Y} Z f := by
    rw [← cancel_mono (A.compμ q h h' Z Y).inv, Category.assoc, Category.assoc, ← id_tensorHom Z f,
      compμ_naturality]
    simp
  associativity X Y Z := by
    rw [← cancel_mono (A.compμ q h h' X (Y ⊗ Z)).inv,
      ← cancel_mono ((A.compPair q h h').obj X ◁ (A.compμ q h h' Y Z).inv)]
    simp only [Category.assoc, ← compμ_assoc]
    simp
  left_unitality X := by
    rw [← compμ_lu]
    simp
  right_unitality X := by
    rw [← compμ_ru]
    simp

/-- Composition along `P` is monoidal. -/
@[implicit_reducible]
def compPairMonoidal {i j l : P} (h : i ≤ j) (h' : j ≤ l) : (A.compPair q h h').Monoidal :=
  (A.compPairCore q h h').toMonoidal

attribute [local instance] compPairMonoidal

/-- The unit along `Q` as the unit along `P`. -/
def unitPt (i : P) : 𝟙_ (A.Cell i i le_rfl q q le_rfl) ≅ (A.row q q le_rfl).unit i :=
  ((A.vpoint q).unitIso i).symm

/-- The product along `Q` of two units along `P`. -/
def unitMul (i : P) :
    (A.row q q le_rfl).unit i ⊗ (A.row q q le_rfl).unit i ≅ (A.row q q le_rfl).unit i :=
  ((A.vprod le_rfl le_rfl).unitIso i).symm

theorem unitMul_hom (i : P) :
    (A.unitMul q i).hom =
      (A.unitPt q i).inv ▷ (A.row q q le_rfl).unit i ≫ (λ_ ((A.row q q le_rfl).unit i)).hom := by
  have t := A.vleftUnitor_unit (le_refl q) i
  rw [map_id_right] at t
  have t' : (A.unitMul q i).inv ≫ (A.unitPt q i).inv ▷ (A.row q q le_rfl).unit i ≫
      (λ_ ((A.row q q le_rfl).unit i)).hom = 𝟙 _ := t
  rw [Iso.inv_comp_eq, Category.comp_id] at t'
  exact t'.symm

/-- Over a point of `P` the two units agree, compatibly with their products. -/
theorem leftUnitor_unitPt (i : P) :
    (λ_ (𝟙_ (A.Cell i i le_rfl q q le_rfl))).hom ≫ (A.unitPt q i).hom =
      ((A.unitPt q i).hom ⊗ₘ (A.unitPt q i).hom) ≫ (A.unitMul q i).hom := by
  rw [unitMul_hom, tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp, leftUnitor_naturality]

@[reassoc]
theorem compPair_map_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {a b c : A.Cell i j h q q le_rfl} {x y z : A.Cell j l h' q q le_rfl}
    (f : a ⟶ b) (g : b ⟶ c) (f' : x ⟶ y) (g' : y ⟶ z) :
    (A.compPair q h h').map (Prod.mkHom f f') ≫ (A.compPair q h h').map (Prod.mkHom g g') =
      (A.compPair q h h').map (Prod.mkHom (f ≫ g) (f' ≫ g')) :=
  ((A.compPair q h h').map_comp _ _).symm

theorem compPair_map_id {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (a : A.Cell i j h q q le_rfl) (x : A.Cell j l h' q q le_rfl) :
    (A.compPair q h h').map (Prod.mkHom (𝟙 a) (𝟙 x)) = 𝟙 _ :=
  (A.compPair q h h').map_id (a, x)

/-- The left unitor along `P`, in terms of pairs. -/
def pairLu {i l : P} (h : i ≤ l) (x : A.Cell i l h q q le_rfl) :
    (A.compPair q le_rfl h).obj ((A.row q q le_rfl).unit i, x) ≅ x :=
  (A.row q q le_rfl).lu h x

theorem pairLu_naturality {i l : P} (h : i ≤ l) {x y : A.Cell i l h q q le_rfl} (f : x ⟶ y) :
    (A.compPair q le_rfl h).map (Prod.mkHom (𝟙 _) f) ≫ (A.pairLu q h y).hom =
      (A.pairLu q h x).hom ≫ f := by
  have e := ((A.row q q le_rfl).mulHom_id_left le_rfl h ((A.row q q le_rfl).unit i) f)
  exact (congrArg (· ≫ _) e).trans ((A.row q q le_rfl).lu_naturality h f)

theorem pairLu_unit {i l : P} (h : i ≤ l) :
    (A.compε q le_rfl h).hom ≫
        (A.compPair q le_rfl h).map
          (Prod.mkHom (A.unitPt q i).hom (𝟙 (𝟙_ (A.Cell i l h q q le_rfl)))) ≫
        (A.pairLu q h _).hom = 𝟙 _ := by
  have t : (A.compPair q le_rfl h).map
      (Prod.mkHom (A.unitPt q i).inv (𝟙 (𝟙_ (A.Cell i l h q q le_rfl)))) ≫
        (A.compε q le_rfl h).inv = (A.pairLu q h _).hom := by
    have e := (A.vpoint q).compIso_lu h
    rw [← Collage.mulHom_id_right] at e
    exact e
  rw [← t, compPair_map_comp_assoc, Iso.hom_inv_id, Category.id_comp, compPair_map_id,
    Category.id_comp]
  exact Iso.hom_inv_id _

theorem pairLu_tensor {i l : P} (h : i ≤ l) (x y : A.Cell i l h q q le_rfl) :
    (A.compμ q le_rfl h ((A.row q q le_rfl).unit i, x) ((A.row q q le_rfl).unit i, y)).hom ≫
        (A.compPair q le_rfl h).map (Prod.mkHom (A.unitMul q i).hom (𝟙 (x ⊗ y))) ≫
          (A.pairLu q h (x ⊗ y)).hom =
      (A.pairLu q h x).hom ⊗ₘ (A.pairLu q h y).hom := by
  have t := (A.vprod (le_refl q) le_rfl).interchange_lu h x y
  rw [← Collage.mulHom_id_right] at t
  have t' : (A.compPair q le_rfl h).map (Prod.mkHom (A.unitMul q i).inv (𝟙 (x ⊗ y))) ≫
      (A.compμ q le_rfl h ((A.row q q le_rfl).unit i, x) ((A.row q q le_rfl).unit i, y)).inv ≫
        ((A.pairLu q h x).hom ⊗ₘ (A.pairLu q h y).hom) = (A.pairLu q h (x ⊗ y)).hom := t
  rw [← t', compPair_map_comp_assoc, Iso.hom_inv_id, Category.id_comp, compPair_map_id,
    Category.id_comp, Iso.hom_inv_id_assoc]

/-- Composition with the unit on the left is the identity. -/
def unitCompIso {i l : P} (h : i ≤ l) :
    Prod.sectR (𝟙_ (A.Cell i i le_rfl q q le_rfl)) (A.Cell i l h q q le_rfl) ⋙
      A.compPair q le_rfl h ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun x ↦ (A.compPair q le_rfl h).mapIso (Iso.prod (A.unitPt q i) (Iso.refl x)) ≪≫
      A.pairLu q h x)
    fun {x y} f ↦ by
      change (A.compPair q le_rfl h).map (Prod.mkHom (𝟙 _) f) ≫
          (A.compPair q le_rfl h).map (Prod.mkHom (A.unitPt q i).hom (𝟙 y)) ≫ _ =
        ((A.compPair q le_rfl h).map (Prod.mkHom (A.unitPt q i).hom (𝟙 x)) ≫ _) ≫ f
      rw [Category.assoc, ← pairLu_naturality, compPair_map_comp_assoc, compPair_map_comp_assoc]
      simp

/-- Composition with the unit on the left is monoidally the identity. -/
instance unitCompIso_isMonoidal {i l : P} (h : i ≤ l) :
    NatTrans.IsMonoidal (A.unitCompIso q h).hom where
  unit := by
    change ((A.compε q le_rfl h).hom ≫ (A.compPair q le_rfl h).map (𝟙 _)) ≫
        (A.compPair q le_rfl h).map
          (Prod.mkHom (A.unitPt q i).hom (𝟙 (𝟙_ (A.Cell i l h q q le_rfl)))) ≫
          (A.pairLu q h _).hom = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact A.pairLu_unit q h
  tensor x y := by
    change ((A.compμ q le_rfl h (𝟙_ _, x) (𝟙_ _, y)).hom ≫
        (A.compPair q le_rfl h).map (Prod.mkHom (λ_ (𝟙_ _)).hom (𝟙 (x ⊗ y)))) ≫
        (A.compPair q le_rfl h).map (Prod.mkHom (A.unitPt q i).hom (𝟙 (x ⊗ y))) ≫
          (A.pairLu q h (x ⊗ y)).hom =
      ((A.compPair q le_rfl h).map (Prod.mkHom (A.unitPt q i).hom (𝟙 x)) ≫
          (A.pairLu q h x).hom ⊗ₘ
        (A.compPair q le_rfl h).map (Prod.mkHom (A.unitPt q i).hom (𝟙 y)) ≫
          (A.pairLu q h y).hom) ≫ 𝟙 _
    rw [Category.comp_id, ← tensorHom_comp_tensorHom, Category.assoc, compPair_map_comp_assoc,
      Category.comp_id, leftUnitor_unitPt, ← pairLu_tensor]
    have n : (A.compPair q le_rfl h).map
        (Prod.mkHom ((A.unitPt q i).hom ⊗ₘ (A.unitPt q i).hom) (𝟙 x ⊗ₘ 𝟙 y)) ≫
          (A.compμ q le_rfl h ((A.row q q le_rfl).unit i, x)
            ((A.row q q le_rfl).unit i, y)).inv = _ :=
      A.compμ_naturality q le_rfl h
        (Prod.mkHom (A.unitPt q i).hom (𝟙 x)) (Prod.mkHom (A.unitPt q i).hom (𝟙 y))
    rw [← cancel_epi (A.compμ q le_rfl h (𝟙_ _, x) (𝟙_ _, y)).inv, Iso.inv_hom_id_assoc,
      ← reassoc_of% n, Iso.inv_hom_id_assoc, compPair_map_comp_assoc, id_tensorHom_id,
      Category.comp_id]

/-- The right unitor along `P`, in terms of pairs. -/
def pairRu {i l : P} (h : i ≤ l) (x : A.Cell i l h q q le_rfl) :
    (A.compPair q h le_rfl).obj (x, (A.row q q le_rfl).unit l) ≅ x :=
  (A.row q q le_rfl).ru h x

theorem pairRu_naturality {i l : P} (h : i ≤ l) {x y : A.Cell i l h q q le_rfl} (f : x ⟶ y) :
    (A.compPair q h le_rfl).map (Prod.mkHom f (𝟙 _)) ≫ (A.pairRu q h y).hom =
      (A.pairRu q h x).hom ≫ f := by
  have e := ((A.row q q le_rfl).mulHom_id_right h le_rfl f ((A.row q q le_rfl).unit l))
  exact (congrArg (· ≫ _) e).trans ((A.row q q le_rfl).ru_naturality h f)

theorem pairRu_unit {i l : P} (h : i ≤ l) :
    (A.compε q h le_rfl).hom ≫
        (A.compPair q h le_rfl).map
          (Prod.mkHom (𝟙 (𝟙_ (A.Cell i l h q q le_rfl))) (A.unitPt q l).hom) ≫
        (A.pairRu q h _).hom = 𝟙 _ := by
  have t : (A.compPair q h le_rfl).map
      (Prod.mkHom (𝟙 (𝟙_ (A.Cell i l h q q le_rfl))) (A.unitPt q l).inv) ≫
        (A.compε q h le_rfl).inv = (A.pairRu q h _).hom := by
    have e := (A.vpoint q).compIso_ru h
    rw [← Collage.mulHom_id_left] at e
    exact e
  rw [← t, compPair_map_comp_assoc, Iso.hom_inv_id, Category.id_comp, compPair_map_id,
    Category.id_comp]
  exact Iso.hom_inv_id _

theorem pairRu_tensor {i l : P} (h : i ≤ l) (x y : A.Cell i l h q q le_rfl) :
    (A.compμ q h le_rfl (x, (A.row q q le_rfl).unit l) (y, (A.row q q le_rfl).unit l)).hom ≫
        (A.compPair q h le_rfl).map (Prod.mkHom (𝟙 (x ⊗ y)) (A.unitMul q l).hom) ≫
          (A.pairRu q h (x ⊗ y)).hom =
      (A.pairRu q h x).hom ⊗ₘ (A.pairRu q h y).hom := by
  have t := (A.vprod (le_refl q) le_rfl).interchange_ru h x y
  rw [← Collage.mulHom_id_left] at t
  have t' : (A.compPair q h le_rfl).map (Prod.mkHom (𝟙 (x ⊗ y)) (A.unitMul q l).inv) ≫
      (A.compμ q h le_rfl (x, (A.row q q le_rfl).unit l) (y, (A.row q q le_rfl).unit l)).inv ≫
        ((A.pairRu q h x).hom ⊗ₘ (A.pairRu q h y).hom) = (A.pairRu q h (x ⊗ y)).hom := t
  rw [← t', compPair_map_comp_assoc, Iso.hom_inv_id, Category.id_comp, compPair_map_id,
    Category.id_comp, Iso.hom_inv_id_assoc]

/-- Composition with the unit on the right is the identity. -/
def compUnitIso {i l : P} (h : i ≤ l) :
    Prod.sectL (A.Cell i l h q q le_rfl) (𝟙_ (A.Cell l l le_rfl q q le_rfl)) ⋙
      A.compPair q h le_rfl ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun x ↦ (A.compPair q h le_rfl).mapIso (Iso.prod (Iso.refl x) (A.unitPt q l)) ≪≫
      A.pairRu q h x)
    fun {x y} f ↦ by
      change (A.compPair q h le_rfl).map (Prod.mkHom f (𝟙 _)) ≫
          (A.compPair q h le_rfl).map (Prod.mkHom (𝟙 y) (A.unitPt q l).hom) ≫ _ =
        ((A.compPair q h le_rfl).map (Prod.mkHom (𝟙 x) (A.unitPt q l).hom) ≫ _) ≫ f
      rw [Category.assoc, ← pairRu_naturality, compPair_map_comp_assoc, compPair_map_comp_assoc]
      simp

/-- Composition with the unit on the right is monoidally the identity. -/
instance compUnitIso_isMonoidal {i l : P} (h : i ≤ l) :
    NatTrans.IsMonoidal (A.compUnitIso q h).hom where
  unit := by
    change ((A.compε q h le_rfl).hom ≫ (A.compPair q h le_rfl).map (𝟙 _)) ≫
        (A.compPair q h le_rfl).map
          (Prod.mkHom (𝟙 (𝟙_ (A.Cell i l h q q le_rfl))) (A.unitPt q l).hom) ≫
          (A.pairRu q h _).hom = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact A.pairRu_unit q h
  tensor x y := by
    change ((A.compμ q h le_rfl (x, 𝟙_ _) (y, 𝟙_ _)).hom ≫
        (A.compPair q h le_rfl).map (Prod.mkHom (𝟙 (x ⊗ y)) (λ_ (𝟙_ _)).hom)) ≫
        (A.compPair q h le_rfl).map (Prod.mkHom (𝟙 (x ⊗ y)) (A.unitPt q l).hom) ≫
          (A.pairRu q h (x ⊗ y)).hom =
      ((A.compPair q h le_rfl).map (Prod.mkHom (𝟙 x) (A.unitPt q l).hom) ≫
          (A.pairRu q h x).hom ⊗ₘ
        (A.compPair q h le_rfl).map (Prod.mkHom (𝟙 y) (A.unitPt q l).hom) ≫
          (A.pairRu q h y).hom) ≫ 𝟙 _
    rw [Category.comp_id, ← tensorHom_comp_tensorHom, Category.assoc, compPair_map_comp_assoc,
      Category.comp_id, leftUnitor_unitPt, ← pairRu_tensor]
    have n : (A.compPair q h le_rfl).map
        (Prod.mkHom (𝟙 x ⊗ₘ 𝟙 y) ((A.unitPt q l).hom ⊗ₘ (A.unitPt q l).hom)) ≫
          (A.compμ q h le_rfl (x, (A.row q q le_rfl).unit l)
            (y, (A.row q q le_rfl).unit l)).inv = _ :=
      A.compμ_naturality q h le_rfl
        (Prod.mkHom (𝟙 x) (A.unitPt q l).hom) (Prod.mkHom (𝟙 y) (A.unitPt q l).hom)
    rw [← cancel_epi (A.compμ q h le_rfl (x, 𝟙_ _) (y, 𝟙_ _)).inv, Iso.inv_hom_id_assoc,
      ← reassoc_of% n, Iso.inv_hom_id_assoc, compPair_map_comp_assoc, id_tensorHom_id,
      Category.comp_id]

/-- The associator along `P`, in terms of pairs. -/
def pairAssoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (a : A.Cell i j h q q le_rfl) (b : A.Cell j l h' q q le_rfl)
    (c : A.Cell l p h'' q q le_rfl) :
    (A.compPair q (h.trans h') h'').obj ((A.compPair q h h').obj (a, b), c) ≅
      (A.compPair q h (h'.trans h'')).obj (a, (A.compPair q h' h'').obj (b, c)) :=
  (A.row q q le_rfl).assoc h h' h'' a b c

/-- The associator along `P` commutes with composition along `Q`. -/
theorem pairAssoc_tensor {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (a a' : A.Cell i j h q q le_rfl) (b b' : A.Cell j l h' q q le_rfl)
    (c c' : A.Cell l p h'' q q le_rfl) :
    μ (A.compPair q (h.trans h') h'') ((A.compPair q h h').obj (a, b), c)
          ((A.compPair q h h').obj (a', b'), c') ≫
        (A.compPair q (h.trans h') h'').map
            (Prod.mkHom (μ (A.compPair q h h') (a, b) (a', b')) (𝟙 (c ⊗ c'))) ≫
          (A.pairAssoc q h h' h'' (a ⊗ a') (b ⊗ b') (c ⊗ c')).hom =
      ((A.pairAssoc q h h' h'' a b c).hom ⊗ₘ (A.pairAssoc q h h' h'' a' b' c').hom) ≫
        μ (A.compPair q h (h'.trans h'')) (a, (A.compPair q h' h'').obj (b, c))
            (a', (A.compPair q h' h'').obj (b', c')) ≫
          (A.compPair q h (h'.trans h'')).map
            (Prod.mkHom (𝟙 (a ⊗ a')) (μ (A.compPair q h' h'') (b, c) (b', c'))) := by
  have t := (A.vprod (le_refl q) le_rfl).interchange_assoc h h' h'' a a' b b' c c'
  rw [← Collage.mulHom_id_left, ← Collage.mulHom_id_right] at t
  have t' : (A.compPair q (h.trans h') h'').map
        (Prod.mkHom (A.compμ q h h' (a, b) (a', b')).inv (𝟙 (c ⊗ c'))) ≫
      (A.compμ q (h.trans h') h'' ((A.compPair q h h').obj (a, b), c)
          ((A.compPair q h h').obj (a', b'), c')).inv ≫
        ((A.pairAssoc q h h' h'' a b c).hom ⊗ₘ (A.pairAssoc q h h' h'' a' b' c').hom) =
      (A.pairAssoc q h h' h'' (a ⊗ a') (b ⊗ b') (c ⊗ c')).hom ≫
        (A.compPair q h (h'.trans h'')).map
            (Prod.mkHom (𝟙 (a ⊗ a')) (A.compμ q h' h'' (b, c) (b', c')).inv) ≫
          (A.compμ q h (h'.trans h'') (a, (A.compPair q h' h'').obj (b, c))
            (a', (A.compPair q h' h'').obj (b', c'))).inv := t
  change (A.compμ q (h.trans h') h'' ((A.compPair q h h').obj (a, b), c)
        ((A.compPair q h h').obj (a', b'), c')).hom ≫
      (A.compPair q (h.trans h') h'').map
        (Prod.mkHom (A.compμ q h h' (a, b) (a', b')).hom (𝟙 (c ⊗ c'))) ≫ _ =
    _ ≫ (A.compμ q h (h'.trans h'') (a, (A.compPair q h' h'').obj (b, c))
        (a', (A.compPair q h' h'').obj (b', c'))).hom ≫
      (A.compPair q h (h'.trans h'')).map
        (Prod.mkHom (𝟙 (a ⊗ a')) (A.compμ q h' h'' (b, c) (b', c')).hom)
  have := isIso_mkHom (A.compμ q h h' (a, b) (a', b')).inv (𝟙 (c ⊗ c'))
  rw [← cancel_epi (A.compμ q (h.trans h') h'' ((A.compPair q h h').obj (a, b), c)
      ((A.compPair q h h').obj (a', b'), c')).inv, Iso.inv_hom_id_assoc,
    ← cancel_epi ((A.compPair q (h.trans h') h'').map
      (Prod.mkHom (A.compμ q h h' (a, b) (a', b')).inv (𝟙 (c ⊗ c')))),
    compPair_map_comp_assoc, Iso.inv_hom_id, Category.id_comp, compPair_map_id, Category.id_comp,
    reassoc_of% t', Iso.inv_hom_id_assoc, compPair_map_comp, Iso.inv_hom_id, Category.id_comp,
    compPair_map_id, Category.comp_id]

/-- The tensor product of a box is bilinear. -/
theorem pointMonoidalPreadditive (i j : P) (h : i ≤ j) :
    MonoidalPreadditive (A.Cell i j h q q le_rfl) :=
  (A.col i j h).monoidalPreadditive q

/-- The tensor product of a box is linear. -/
theorem pointMonoidalLinear (i j : P) (h : i ≤ j) :
    letI := A.pointMonoidalPreadditive q i j h
    MonoidalLinear k (A.Cell i j h q q le_rfl) :=
  (A.col i j h).monoidalLinear q

end Plane

end BraidedDualizability.BrTensModel

end
