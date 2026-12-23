import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.DrinfeldCenter.PointedCenter
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Canon.Lemmas.TensorCat.PivotalDim
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the induced pivotal structure on the Drinfeld centre

* The induced pivotal structure assigns to an object of the centre the pivot of its underlying
  object: read in `C` through the forgetful functor, for an object given by an object of `C`
  and a half-braiding, and for the inverses.
* The pivot intertwines the half-braiding of an object with that of its double dual, on either
  side, and the half-braiding of the double dual is the half-braiding of the object carried
  along the pivot.
* The family is a pivotal structure: read in `C`, it is natural and compatible with the tensor
  product.
* The induced pivotal structure is the only pivotal structure of the centre lying over that of
  `C`, and the only one whose evaluations `X ⊗ Xᘁ ⟶ 𝟙` lie over those of `C`.
* The forgetful functor sends the traces and the dimensions of the centre with the induced
  pivotal structure to those of `C`, and the centre of a spherical category is spherical.
* The duals that the induced pivotal structure refers to: the underlying object of the dual,
  its half-braiding, the evaluation and the coevaluation, read in `C`; the half-braidings of
  the dual and of the double dual at the unit object; the pivot of the dual is the inverse of
  the mate of the pivot; the dual is a left dual as well, with coevaluation and evaluation lying
  over those of `C`.
* The half-braiding of an object of the centre at the dual of an object of `C`, a left dual
  through the pivot of `C`, is the bent inverse half-braiding (Müger, Lemma 3.8); so is the
  braiding of the centre with a dual, through the induced pivotal structure.
* The strict pivotal setting of Müger: where the double dual of the underlying object is the
  object and its pivot is the identity, the same holds in the centre.
* A braided category: on an object with the braiding as half-braiding the pivot is that of the
  object, and the dual and the double dual carry the braiding again.
* The pointed category of an abelian group with the pivotal structure of a character `κ`: on
  the object of the centre given by an element `g` and a character `χ` the pivot is the scalar
  `κ g`, whatever `χ` is, and on its dual it is `κ (-g)`; different characters induce different
  pivotal structures on the centre.
* The group `ℤ/3` over the field `ℤ/7`: a pivot of scalar `2`; the pivot induced from the
  trivial pivotal structure is not the isomorphism to the double dual that the braiding of the
  centre makes; the structure induced from a character of order three is not the one induced
  from the trivial character, although the two agree at the unit object.
-/

namespace TensorCat

namespace InducedPivotalSanity

open CategoryTheory MonoidalCategory DrinfeldCenter

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

/-- The induced pivotal structure assigns to an object `Z` of the centre the pivot of its
underlying object: the forgetful functor sends the isomorphism from `Z` to its double dual to
the pivot of the underlying object of `Z`, and its inverse to the inverse. -/
theorem forget_map_pivotalIso_hom_and_inv (Z : DrinfeldCenter C) :
    (forget C).map ((inducedPivotal C).pivotalIso Z).hom =
        (PivotalCategoryB.pivotalIso ((forget C).obj Z)).hom ∧
      (forget C).map ((inducedPivotal C).pivotalIso Z).inv =
        (PivotalCategoryB.pivotalIso ((forget C).obj Z)).inv :=
  ⟨rfl, rfl⟩

/-- For the object of the centre given by an object `A` of `C` and a half-braiding `γ`: the
dual lies over the dual of `A`, the double dual over the double dual of `A`, and the induced
pivotal structure assigns to `(A, γ)` the pivot of `A`. -/
theorem forget_map_pivotalIso_mk (A : C) (γ : HalfBraiding A) :
    (forget C).obj ((mk A γ)ᘁ : DrinfeldCenter C) = Aᘁ ∧
      (forget C).obj (((mk A γ)ᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) = (Aᘁ)ᘁ ∧
      (forget C).map ((inducedPivotal C).pivotalIso (mk A γ)).hom =
        (PivotalCategoryB.pivotalIso A).hom :=
  ⟨rfl, rfl, rfl⟩

/-- The pivot is a morphism of the centre: it intertwines the half-braiding of an object `Z`
with the half-braiding of the double dual of `Z`, at every object `U` of `C`. -/
theorem pivotalIso_hom_whiskerRight_comp_halfBraiding (Z : DrinfeldCenter C) (U : C) :
    (forget C).map ((inducedPivotal C).pivotalIso Z).hom ▷ U ≫
        (halfBraiding ((Zᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) U).hom =
      (halfBraiding Z U).hom ≫ U ◁ (forget C).map ((inducedPivotal C).pivotalIso Z).hom :=
  halfBraiding_comm ((inducedPivotal C).pivotalIso Z).hom U

/-- The same compatibility for the half-braidings taken on the opposite side, the inverses of
the stored ones: the half-braiding of the double dual after the pivot is the pivot after the
half-braiding of the object. -/
theorem whiskerLeft_pivotalIso_hom_comp_halfBraiding_inv (Z : DrinfeldCenter C) (U : C) :
    U ◁ (forget C).map ((inducedPivotal C).pivotalIso Z).hom ≫
        (halfBraiding ((Zᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) U).inv =
      (halfBraiding Z U).inv ≫ (forget C).map ((inducedPivotal C).pivotalIso Z).hom ▷ U := by
  rw [Iso.comp_inv_eq, Category.assoc, pivotalIso_hom_whiskerRight_comp_halfBraiding,
    Iso.inv_hom_id_assoc]

/-- The half-braiding of the double dual of an object of the centre is the half-braiding of
the object carried along the pivot. -/
theorem halfBraiding_rightDual_rightDual_hom (Z : DrinfeldCenter C) (U : C) :
    (halfBraiding ((Zᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) U).hom =
      (forget C).map ((inducedPivotal C).pivotalIso Z).inv ▷ U ≫ (halfBraiding Z U).hom ≫
        U ◁ (forget C).map ((inducedPivotal C).pivotalIso Z).hom := by
  rw [← pivotalIso_hom_whiskerRight_comp_halfBraiding, ← comp_whiskerRight_assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, id_whiskerRight,
    Category.id_comp]

/-- The family is natural: read in `C`, a morphism of the centre followed by the pivot of its
target is the pivot of its source followed by the double dual of the morphism. -/
theorem forget_map_comp_pivotalIso_hom {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    (forget C).map (f ≫ ((inducedPivotal C).pivotalIso Y).hom) =
      (forget C).map ((inducedPivotal C).pivotalIso X).hom ≫ (((forget C).map f)ᘁ)ᘁ :=
  PivotalCategoryB.pivotalIso_naturality ((forget C).map f)

/-- The family is compatible with the tensor product: read in `C`, the pivot of a tensor
product of objects of the centre, followed by the comparison of double duals, is the tensor
product of the pivots. -/
theorem forget_map_pivotalIso_tensor (X Y : DrinfeldCenter C) :
    (forget C).map ((inducedPivotal C).pivotalIso (X ⊗ Y)).hom ≫
        doubleDualTensorHom ((forget C).obj X) ((forget C).obj Y) =
      (forget C).map ((inducedPivotal C).pivotalIso X).hom ⊗ₘ
        (forget C).map ((inducedPivotal C).pivotalIso Y).hom :=
  PivotalCategoryB.pivotalIso_tensor ((forget C).obj X) ((forget C).obj Y)

/-- A pivotal structure of the centre is the induced one exactly when its isomorphisms lie
over the pivots of `C`: the induced pivotal structure is the only pivotal structure of the
centre with this property. -/
theorem eq_inducedPivotal_iff (P : PivotalCategoryB (DrinfeldCenter C)) :
    P = inducedPivotal C ↔ ∀ Z : DrinfeldCenter C,
      (forget C).map (P.pivotalIso Z).hom =
        (PivotalCategoryB.pivotalIso ((forget C).obj Z)).hom := by
  constructor
  · rintro rfl Z
    rfl
  · intro h
    obtain ⟨j, hn, ht⟩ := P
    have hj : j = fun Z => (inducedPivotal C).pivotalIso Z :=
      funext fun Z => Iso.ext (hom_ext (h Z))
    subst hj
    rfl

/-- The forgetful functor sends the left trace and the right trace of an endomorphism of the
centre, and the dimension of an object of the centre, all taken with the induced pivotal
structure, to those of `C`. -/
theorem forget_map_leftTrace_and_rightTrace_and_dim {Z : DrinfeldCenter C} (f : Z ⟶ Z) :
    (forget C).map (@PivotalCategoryB.leftTrace _ _ _ _ (inducedPivotal C) Z f) =
        PivotalCategoryB.leftTrace ((forget C).map f) ∧
      (forget C).map (@PivotalCategoryB.rightTrace _ _ _ _ (inducedPivotal C) Z f) =
        PivotalCategoryB.rightTrace ((forget C).map f) ∧
      (forget C).map (@PivotalCategoryB.dim _ _ _ _ (inducedPivotal C) Z) =
        PivotalCategoryB.dim ((forget C).obj Z) :=
  ⟨DrinfeldCenter.forget_map_leftTrace f, DrinfeldCenter.forget_map_rightTrace f,
    DrinfeldCenter.forget_map_dim Z⟩

/-- If `C` is spherical, the centre with the induced pivotal structure is spherical. -/
theorem isSpherical_inducedPivotal [IsSpherical C] :
    @IsSpherical (DrinfeldCenter C) _ _ _ (inducedPivotal C) :=
  DrinfeldCenter.instIsSpherical

/-- The dual of the object of the centre given by an object `A` of `C` and a half-braiding
`b`, and its pivotal isomorphism, read in `C`: the dual lies over the dual of `A`; its
half-braiding at `U` creates `A` and its dual on the right by the coevaluation, applies the
inverse of `b` at `U` in the middle, and removes a pair on the left by the evaluation; the
coevaluation and the evaluation of the centre lie over those of `C`; and the pivotal
isomorphism lies over the pivotal isomorphism of `A`. -/
theorem forget_rightDual_mk_and_pivotalIso (A : C) (b : HalfBraiding A) (U : C) :
    (forget C).obj ((mk A b)ᘁ : DrinfeldCenter C) = Aᘁ ∧
      (halfBraiding ((mk A b)ᘁ : DrinfeldCenter C) U).hom =
        (𝟙 _ ⊗≫ (Aᘁ ⊗ U) ◁ η_ A Aᘁ ⊗≫ Aᘁ ◁ (b.β U).inv ▷ Aᘁ ⊗≫
          ε_ A Aᘁ ▷ (U ⊗ Aᘁ) ⊗≫ 𝟙 _ : Aᘁ ⊗ U ⟶ U ⊗ Aᘁ) ∧
      (forget C).map (η_ (mk A b) ((mk A b)ᘁ : DrinfeldCenter C)) = η_ A Aᘁ ∧
      (forget C).map (ε_ (mk A b) ((mk A b)ᘁ : DrinfeldCenter C)) = ε_ A Aᘁ ∧
      (forget C).map (PivotalCategoryB.pivotalIso (mk A b)).hom =
        (PivotalCategoryB.pivotalIso A).hom :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The pivotal isomorphism and the half-braiding of the double dual, written out for the
object of the centre given by an object `A` of `C` and a half-braiding `b`.  Let `e` be the
inverse of the half-braiding of its dual at `U`.  The underlying morphism of the pivotal
isomorphism carries `b` at `U` to the morphism that creates the dual of `A` and its dual on the
right by the coevaluation, applies `e` in the middle, and removes a pair on the left by the
evaluation. -/
theorem forget_map_pivotalIso_mk_hom_whiskerRight_comp_bent (A : C) (b : HalfBraiding A) (U : C)
    (e : U ⊗ Aᘁ ⟶ Aᘁ ⊗ U) (he : e = (halfBraiding ((mk A b)ᘁ : DrinfeldCenter C) U).inv) :
    (forget C).map (PivotalCategoryB.pivotalIso (mk A b)).hom ▷ U ≫
        (𝟙 _ ⊗≫ ((Aᘁ)ᘁ ⊗ U) ◁ η_ Aᘁ (Aᘁ)ᘁ ⊗≫ (Aᘁ)ᘁ ◁ e ▷ (Aᘁ)ᘁ ⊗≫
          ε_ Aᘁ (Aᘁ)ᘁ ▷ (U ⊗ (Aᘁ)ᘁ) ⊗≫ 𝟙 _ : (Aᘁ)ᘁ ⊗ U ⟶ U ⊗ (Aᘁ)ᘁ) =
      (b.β U).hom ≫ U ◁ (forget C).map (PivotalCategoryB.pivotalIso (mk A b)).hom := by
  subst he
  exact halfBraiding_comm (PivotalCategoryB.pivotalIso (mk A b)).hom U

/-- The half-braiding of the dual of an object of the centre at the unit object is the
canonical isomorphism, the right unit constraint followed by the inverse of the left one; so is
that of the double dual, and the pivotal isomorphism carries the half-braiding of the object at
the unit object to it. -/
theorem halfBraiding_rightDual_tensorUnit_hom_and_pivotalIso (X : DrinfeldCenter C) :
    (halfBraiding (Xᘁ : DrinfeldCenter C) (𝟙_ C)).hom =
        (ρ_ (((forget C).obj X)ᘁ : C)).hom ≫ (λ_ (((forget C).obj X)ᘁ : C)).inv ∧
      (halfBraiding ((Xᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) (𝟙_ C)).hom =
        (ρ_ ((((forget C).obj X)ᘁ : C)ᘁ : C)).hom ≫
          (λ_ ((((forget C).obj X)ᘁ : C)ᘁ : C)).inv ∧
      (forget C).map (PivotalCategoryB.pivotalIso X).hom ▷ 𝟙_ C ≫
          (halfBraiding ((Xᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) (𝟙_ C)).hom =
        (halfBraiding X (𝟙_ C)).hom ≫ 𝟙_ C ◁ (forget C).map (PivotalCategoryB.pivotalIso X).hom :=
  ⟨halfBraiding_rightDual_hom_unit X, halfBraiding_rightDual_hom_unit (Xᘁ : DrinfeldCenter C),
    halfBraiding_comm (PivotalCategoryB.pivotalIso X).hom (𝟙_ C)⟩

/-- The pivotal isomorphism of the dual, followed by the mate of the pivotal isomorphism, is the
identity of the dual. -/
theorem pivotalIso_rightDual_hom_comp_rightAdjointMate (X : DrinfeldCenter C) :
    (PivotalCategoryB.pivotalIso (Xᘁ : DrinfeldCenter C)).hom ≫
        ((PivotalCategoryB.pivotalIso X).hom)ᘁ = 𝟙 (Xᘁ : DrinfeldCenter C) :=
  hom_ext (by
    rw [Functor.map_comp, forget_map_rightAdjointMate]
    exact PivotalCategoryB.pivotalIso_rightDual_hom_comp ((forget C).obj X))

/-- The dual of an object of the centre is a left dual as well, through the pivotal
isomorphism: the morphisms `𝟙 ⟶ Xᘁ ⊗ X` and `X ⊗ Xᘁ ⟶ 𝟙` of the centre, made of the
coevaluation and the evaluation of the dual with the double dual and of the pivotal
isomorphism, lie over the morphisms of `C` made in the same way. -/
theorem forget_map_pivotal_coevaluation_and_evaluation (X : DrinfeldCenter C) :
    (forget C).map (η_ Xᘁ Xᘁᘁ ≫ Xᘁ ◁ (PivotalCategoryB.pivotalIso X).inv) =
        η_ (((forget C).obj X)ᘁ : C) ((((forget C).obj X)ᘁ : C)ᘁ : C) ≫
          (((forget C).obj X)ᘁ : C) ◁ (PivotalCategoryB.pivotalIso ((forget C).obj X)).inv ∧
      (forget C).map ((PivotalCategoryB.pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ) =
        (PivotalCategoryB.pivotalIso ((forget C).obj X)).hom ▷ (((forget C).obj X)ᘁ : C) ≫
          ε_ (((forget C).obj X)ᘁ : C) ((((forget C).obj X)ᘁ : C)ᘁ : C) :=
  ⟨rfl, rfl⟩

/-- The half-braiding of an object `(A, b)` of the centre at the dual of an object `U` of `C`,
the dual being a left dual of `U` through the pivotal isomorphism of `C` (Müger, Lemma 3.8): it
creates the dual of `U` and `U` on the left by the coevaluation of the dual with the double dual
followed by the inverse pivotal isomorphism, applies the inverse of the half-braiding at `U`
in the middle, and removes `U` and its dual on the right by the pivotal isomorphism followed
by the evaluation.  The half-braiding of the double dual at the dual of `U` is this isomorphism
carried along the pivotal isomorphism of the centre. -/
theorem halfBraiding_rightDual_hom_eq_and_rightDual_rightDual (A : C) (b : HalfBraiding A)
    (U : C) :
    (b.β Uᘁ).hom =
        (𝟙 _ ⊗≫ (η_ Uᘁ Uᘁᘁ ≫ Uᘁ ◁ (PivotalCategoryB.pivotalIso U).inv) ▷ (A ⊗ Uᘁ) ⊗≫
          Uᘁ ◁ (b.β U).inv ▷ Uᘁ ⊗≫
            (Uᘁ ⊗ A) ◁ ((PivotalCategoryB.pivotalIso U).hom ▷ Uᘁ ≫ ε_ Uᘁ Uᘁᘁ) ⊗≫
              𝟙 _ : A ⊗ Uᘁ ⟶ Uᘁ ⊗ A) ∧
      halfBraiding (((mk A b)ᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) Uᘁ =
        whiskerRightIso ((forget C).mapIso (PivotalCategoryB.pivotalIso (mk A b)).symm) Uᘁ ≪≫
          b.β Uᘁ ≪≫
            whiskerLeftIso Uᘁ ((forget C).mapIso (PivotalCategoryB.pivotalIso (mk A b))) := by
  refine ⟨?_, Iso.ext (halfBraiding_rightDual_rightDual_hom (mk A b) Uᘁ)⟩
  have h : (b.β Uᘁ).hom = ExactPairing.rotateLeft Uᘁᘁ Uᘁ (b.β Uᘁᘁ).inv :=
    HalfBraiding.β_hom_eq_rotateLeft b Uᘁ Uᘁᘁ
  have n : (b.β Uᘁᘁ).inv =
      (PivotalCategoryB.pivotalIso U).inv ▷ A ≫ (b.β U).inv ≫
        A ◁ (PivotalCategoryB.pivotalIso U).hom := by
    apply Iso.inv_ext
    rw [← b.naturality_assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id]
  rw [h, ExactPairing.rotateLeft_eq, n]
  monoidal

/-- The braiding of the centre with a dual, the dual of `Y` being a left dual of `Y` through
the pivotal isomorphism (Müger, Lemma 3.8, in the centre, whose braiding is the half-braiding
of its first argument): it creates the dual of `Y` and `Y` on the left by the coevaluation of
the dual with the double dual followed by the inverse pivotal isomorphism, applies the inverse
braiding of `X` with `Y` in the middle, and removes `Y` and its dual on the right by the
pivotal isomorphism followed by the evaluation. -/
theorem braiding_rightDual_hom_eq (X Y : DrinfeldCenter C) :
    (β_ X (Yᘁ : DrinfeldCenter C)).hom =
      (𝟙 _ ⊗≫
        (η_ Yᘁ Yᘁᘁ ≫ Yᘁ ◁ (PivotalCategoryB.pivotalIso Y).inv) ▷ (X ⊗ (Yᘁ : DrinfeldCenter C)) ⊗≫
        (Yᘁ : DrinfeldCenter C) ◁ (β_ X Y).inv ▷ (Yᘁ : DrinfeldCenter C) ⊗≫
          ((Yᘁ : DrinfeldCenter C) ⊗ X) ◁
            ((PivotalCategoryB.pivotalIso Y).hom ▷ Yᘁ ≫ ε_ Yᘁ Yᘁᘁ) ⊗≫ 𝟙 _ :
        X ⊗ (Yᘁ : DrinfeldCenter C) ⟶ (Yᘁ : DrinfeldCenter C) ⊗ X) := by
  have h : (β_ X (Yᘁ : DrinfeldCenter C)).hom =
      ExactPairing.rotateLeft ((Yᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) (Yᘁ : DrinfeldCenter C)
        (β_ X ((Yᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C)).inv :=
    HalfBraiding.β_hom_eq_rotateLeft (Sigma.snd (Center.ofBraidedObj X)) Yᘁ Yᘁᘁ
  have n : (β_ X ((Yᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C)).inv =
      (PivotalCategoryB.pivotalIso Y).inv ▷ X ≫ (β_ X Y).inv ≫
        X ◁ (PivotalCategoryB.pivotalIso Y).hom := by
    apply Iso.inv_ext
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id_assoc,
      ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  rw [h, ExactPairing.rotateLeft_eq, n]
  monoidal

/-- The forgetful functor sends the right trace of an endomorphism of the centre, taken with
the pivotal isomorphism and the coevaluation and evaluation of the centre, to the right trace
of the underlying endomorphism. -/
theorem forget_map_coevaluation_comp_pivotalIso_hom_comp_evaluation {X : DrinfeldCenter C} (f : X ⟶ X) :
    (forget C).map (η_ X Xᘁ ≫ (f ≫ (PivotalCategoryB.pivotalIso X).hom) ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ) =
      PivotalCategoryB.rightTrace ((forget C).map f) := by
  simp only [PivotalCategoryB.rightTrace, Functor.map_comp, forget_map_whiskerRight]
  rfl

/-- The forgetful functor sends the left trace of an endomorphism of the centre, taken with the
pivotal isomorphism and the coevaluation and evaluation of the centre, to the left trace of the
underlying endomorphism. -/
theorem forget_map_coevaluation_comp_pivotalIso_inv_comp_evaluation {X : DrinfeldCenter C} (f : X ⟶ X) :
    (forget C).map (η_ Xᘁ Xᘁᘁ ≫ Xᘁ ◁ ((PivotalCategoryB.pivotalIso X).inv ≫ f) ≫ ε_ X Xᘁ) =
      PivotalCategoryB.leftTrace ((forget C).map f) := by
  simp only [PivotalCategoryB.leftTrace, Functor.map_comp, forget_map_whiskerLeft]
  rfl

/-- If `C` is spherical, the left and the right trace of an endomorphism of the centre, taken
with the pivotal isomorphisms of the centre, are equal. -/
theorem coevaluation_comp_pivotalIso_inv_eq_of_isSpherical [IsSpherical C] {X : DrinfeldCenter C} (f : X ⟶ X) :
    η_ Xᘁ Xᘁᘁ ≫ Xᘁ ◁ ((PivotalCategoryB.pivotalIso X).inv ≫ f) ≫ ε_ X Xᘁ =
      η_ X Xᘁ ≫ (f ≫ (PivotalCategoryB.pivotalIso X).hom) ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ :=
  hom_ext (by
    rw [forget_map_coevaluation_comp_pivotalIso_inv_comp_evaluation,
      forget_map_coevaluation_comp_pivotalIso_hom_comp_evaluation]
    exact IsSpherical.leftTrace_eq_rightTrace ((forget C).map f))

/-- The strict pivotal setting of Müger: when the double dual of the underlying object of
an object of the centre is that object and the pivotal isomorphism of `C` there is the
identity, the double dual of the object of the centre is the object itself, with its
half-braiding, and its pivotal isomorphism is the identity. -/
theorem exists_eq_rightDual_rightDual_and_pivotalIso_eq_eqToIso (X : DrinfeldCenter C)
    (h : (forget C).obj X = ((((forget C).obj X)ᘁ : C)ᘁ : C))
    (hφ : (PivotalCategoryB.pivotalIso ((forget C).obj X)).hom = eqToHom h) :
    ∃ h' : X = ((Xᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C),
      PivotalCategoryB.pivotalIso X = eqToIso h' := by
  have key : ∀ {Y Z : DrinfeldCenter C} (f : Y ⟶ Z) (e : (forget C).obj Y = (forget C).obj Z),
      (forget C).map f = eqToHom e → ∃ e' : Y = Z, f = eqToHom e' := by
    intro Y Z f e hf
    obtain ⟨A, b⟩ := Y
    obtain ⟨A', b'⟩ := Z
    change A = A' at e
    subst e
    have hf' : (forget C).map f = 𝟙 A := hf
    have hβ : b.β = b'.β := by
      funext U
      apply Iso.ext
      have c : 𝟙 A ▷ U ≫ (b'.β U).hom = (b.β U).hom ≫ U ◁ 𝟙 A := by
        have c := halfBraiding_comm f U
        rw [hf'] at c
        exact c
      rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id] at c
      exact c.symm
    have hb : b = b' := by
      cases b
      cases b'
      cases hβ
      rfl
    subst hb
    exact ⟨rfl, hom_ext hf'⟩
  obtain ⟨h', e⟩ := key (PivotalCategoryB.pivotalIso X).hom h hφ
  exact ⟨h', Iso.ext e⟩

/-- A pivotal structure of the centre is the induced one exactly when the evaluation
`X ⊗ Xᘁ ⟶ 𝟙` that it makes of the dual of every object `X` of the centre, its isomorphism from
`X` to the double dual followed by the evaluation of the dual with the double dual, lies over
the evaluation that the pivotal structure of `C` makes of the dual of the underlying object. -/
theorem eq_inducedPivotal_iff_forget_map_evaluation (P : PivotalCategoryB (DrinfeldCenter C)) :
    P = inducedPivotal C ↔ ∀ X : DrinfeldCenter C,
      (forget C).map ((P.pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ) =
        (PivotalCategoryB.pivotalIso ((forget C).obj X)).hom ▷ (((forget C).obj X)ᘁ : C) ≫
          ε_ (((forget C).obj X)ᘁ : C) ((((forget C).obj X)ᘁ : C)ᘁ : C) := by
  have key : ∀ {A : C} (a a' : A ⟶ ((Aᘁ : C)ᘁ : C)),
      a ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) =
        a' ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) → a = a' := by
    intro A a a' e
    have u : (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _ := by
      rw [← unitors_equal, Iso.inv_hom_id]
    have r : ∀ c : A ⟶ ((Aᘁ : C)ᘁ : C),
        (tensorRightHomEquiv A (Aᘁ : C) ((Aᘁ : C)ᘁ : C) (𝟙_ C)).symm (c ≫ (λ_ _).inv) =
          c ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
      intro c
      simp [tensorRightHomEquiv, u]
    rw [← r a, ← r a'] at e
    exact (cancel_mono (λ_ _).inv).1
      ((tensorRightHomEquiv A (Aᘁ : C) ((Aᘁ : C)ᘁ : C) (𝟙_ C)).symm.injective e)
  rw [eq_inducedPivotal_iff]
  constructor
  · intro h X
    rw [Functor.map_comp, forget_map_whiskerRight, h X]
    rfl
  · intro h X
    apply key
    have hX := h X
    rw [Functor.map_comp, forget_map_whiskerRight] at hX
    exact hX

end General

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [PivotalCategoryB C]

/-- In a braided pivotal category, on the object of the centre given by an object `X` with the
braiding as half-braiding, the induced pivotal structure is the pivot of `X`. -/
theorem forget_map_pivotalIso_ofBraided (X : C) :
    (forget C).map ((inducedPivotal C).pivotalIso ((ofBraided C).obj X)).hom =
      (PivotalCategoryB.pivotalIso X).hom :=
  rfl

/-- For a braided pivotal category and the object of the centre given by an object `X` with
the braiding as half-braiding: the dual and the double dual carry the braiding of `Xᘁ` and of
`Xᘁᘁ` as half-braidings, and the pivotal isomorphism lies over the pivotal isomorphism of
`X`. -/
theorem pivotalIso_ofBraided (X U : C) :
    (halfBraiding ((ofBraided C).obj X)ᘁ U).hom = (β_ Xᘁ U).hom ∧
      (halfBraiding (((ofBraided C).obj X)ᘁ)ᘁ U).hom = (β_ (Xᘁ)ᘁ U).hom ∧
      (forget C).map (PivotalCategoryB.pivotalIso ((ofBraided C).obj X)).hom =
        (PivotalCategoryB.pivotalIso X).hom := by
  have h1 : (halfBraiding ((ofBraided C).obj X)ᘁ U).hom = (β_ Xᘁ U).hom :=
    ExactPairing.rotate_braiding_inv X Xᘁ U
  have h1' : (halfBraiding ((ofBraided C).obj X)ᘁ U).inv = (β_ Xᘁ U).inv :=
    congrArg Iso.inv (Iso.ext h1 : halfBraiding ((ofBraided C).obj X)ᘁ U = β_ Xᘁ U)
  refine ⟨h1, ?_, rfl⟩
  have h2 : (halfBraiding (((ofBraided C).obj X)ᘁ)ᘁ U).hom =
      ExactPairing.rotate Xᘁ (Xᘁ)ᘁ (halfBraiding ((ofBraided C).obj X)ᘁ U).inv := rfl
  rw [h2, h1']
  exact ExactPairing.rotate_braiding_inv Xᘁ (Xᘁ)ᘁ U

end Braided

section PointedCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

attribute [local instance] Pointed.rigidCategory

/-- The pointed category of an abelian group with the pivotal structure of a character `κ`,
whose pivot at an object of degree `x` is the scalar `κ x`.  On the object of the centre given
by an element `g` and a character `χ`, the object of degree `g` whose half-braiding at an
object of degree `u` is the scalar `χ u`, the induced pivotal structure is the scalar `κ g`: it
does not depend on the half-braiding. -/
theorem scalar_forget_map_pivotalIso_charObj (κ : G → Rˣ)
    (hκ : ∀ u v, κ (u + v) = κ u * κ v) (g : G) (χ : G → Rˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    Pointed.scalar ((forget (Pointed b)).map
      ((@inducedPivotal (Pointed b) _ _ _ (Pointed.pivotalOfCharacter κ hκ)).pivotalIso
        (Pointed.charObj g χ hχ)).hom) = κ g :=
  rfl

/-- For any pivotal structure on the pointed category whose pivot at an object of degree `x`
is the scalar `κ x`: the dual of the object of the centre given by an element `g` and a
character `χ` has degree `-g`, its half-braiding at an object of degree `u` is the scalar
`(χ u)⁻¹`, and the induced pivotal structure on it is the scalar `κ (-g)`. -/
theorem scalar_forget_map_pivotalIso_rightDual_charObj [PivotalCategoryB (Pointed b)]
    (κ : G → Rˣ)
    (hκ : ∀ x : Pointed b, Pointed.scalar (PivotalCategoryB.pivotalIso x).hom = κ x.deg) (g : G)
    (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (u : Pointed b) :
    (forget (Pointed b)).obj ((Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))ᘁ) = ⟨-g⟩ ∧
      Pointed.scalar (halfBraiding
        ((Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))ᘁ) u).hom = ↑(χ u.deg)⁻¹ ∧
      Pointed.scalar ((forget (Pointed b)).map
        ((inducedPivotal (Pointed b)).pivotalIso
          ((Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))ᘁ)).hom) = κ (-g) :=
  ⟨rfl, (Pointed.scalar_rotate _ _).trans (Pointed.scalar_halfBraiding_charObj_inv g χ hχ u),
    hκ ⟨-g⟩⟩

/-- The pivotal structures that two characters of the group induce on the centre of the
pointed category are equal only when the characters are equal. -/
theorem inducedPivotal_pivotalOfCharacter_eq_iff (κ κ' : G → Rˣ)
    (hκ : ∀ u v, κ (u + v) = κ u * κ v) (hκ' : ∀ u v, κ' (u + v) = κ' u * κ' v) :
    @inducedPivotal (Pointed b) _ _ _ (Pointed.pivotalOfCharacter κ hκ) =
        @inducedPivotal (Pointed b) _ _ _ (Pointed.pivotalOfCharacter κ' hκ') ↔ κ = κ' := by
  constructor
  · intro h
    funext g
    apply Units.ext
    exact congrArg (fun P : PivotalCategoryB (DrinfeldCenter (Pointed b)) =>
      Pointed.scalar ((forget (Pointed b)).map
        (P.pivotalIso (Pointed.charObj g (fun _ => 1) (fun _ _ => (mul_one 1).symm))).hom)) h
  · rintro rfl
    rfl

end PointedCategory

section CyclicGroup

attribute [local instance] Pointed.rigidCategory

/-- The unit `2` of `ℤ/7`, an element of order three. -/
def two : (ZMod 7)ˣ :=
  ⟨2, 4, by decide, by decide⟩

/-- The character of `ℤ/3` with values in `ℤ/7` that sends the generator to `2`. -/
def chi (u : ZMod 3) : (ZMod 7)ˣ :=
  two ^ u.val

/-- The map `chi` is a character. -/
theorem chi_add (u v : ZMod 3) : chi (u + v) = chi u * chi v := by
  revert u v; decide

/-- The bicharacter of `ℤ/3` with values in `ℤ/7` that is constantly one. -/
def trivialPairing : Bicharacter (ZMod 3) (ZMod 7) where
  toFun _ _ := 1
  map_add_left _ _ _ := (mul_one 1).symm
  map_add_right _ _ _ := (mul_one 1).symm

/-- In the pointed category of `ℤ/3` over `ℤ/7` with the pivotal structure of the character
`chi`, the induced pivotal structure on the object of the centre given by the element `1` and
the character `chi` is the scalar `2`, and on the object given by the element `2` and the
trivial character it is the scalar `4`. -/
theorem scalar_forget_map_pivotalIso_charObj_chi :
    Pointed.scalar ((forget (Pointed trivialPairing)).map
        ((@inducedPivotal (Pointed trivialPairing) _ _ _
          (Pointed.pivotalOfCharacter chi chi_add)).pivotalIso
            (Pointed.charObj 1 chi chi_add)).hom) = 2 ∧
      Pointed.scalar ((forget (Pointed trivialPairing)).map
        ((@inducedPivotal (Pointed trivialPairing) _ _ _
          (Pointed.pivotalOfCharacter chi chi_add)).pivotalIso
            (Pointed.charObj 2 (fun _ => 1) (fun _ _ => (mul_one 1).symm))).hom) = 4 :=
  ⟨(scalar_forget_map_pivotalIso_charObj chi chi_add 1 chi chi_add).trans (by decide),
    (scalar_forget_map_pivotalIso_charObj chi chi_add 2 _ _).trans (by decide)⟩

/-- In the pointed category of `ℤ/3` over `ℤ/7` with a pivotal structure whose pivots are all
the scalar `1`, the induced pivotal structure on the object of the centre given by the element
`1` and the character `chi` is not the isomorphism to the double dual that the braiding of the
centre makes: the first is the scalar `1` and the second the scalar `4`. -/
theorem pivotalIso_charObj_chi_ne_rightDualIso_exactPairing_swap
    [PivotalCategoryB (Pointed trivialPairing)]
    (hP : ∀ x : Pointed trivialPairing, Pointed.scalar (PivotalCategoryB.pivotalIso x).hom = 1) :
    (inducedPivotal (Pointed trivialPairing)).pivotalIso
        (Pointed.charObj (b := trivialPairing) 1 chi chi_add) ≠
      rightDualIso (BraidedCategory.exactPairing_swap
        (Pointed.charObj (b := trivialPairing) 1 chi chi_add)
        (Pointed.charObj (b := trivialPairing) 1 chi chi_add)ᘁ) HasRightDual.exact := by
  intro h
  have h2 := PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation
    (BraidedCategory.exactPairing_swap
      (Pointed.charObj (b := trivialPairing) 1 chi chi_add)
      ((Pointed.charObj (b := trivialPairing) 1 chi chi_add)ᘁ))
  have h3 := congrArg (fun f => Pointed.scalar ((forget (Pointed trivialPairing)).map f)) h2
  have h4 : Pointed.scalar ((forget (Pointed trivialPairing)).map
      (rightDualIso (BraidedCategory.exactPairing_swap
        (Pointed.charObj (b := trivialPairing) 1 chi chi_add)
        (Pointed.charObj (b := trivialPairing) 1 chi chi_add)ᘁ) HasRightDual.exact).hom) * 1 =
      ((chi (-1) : (ZMod 7)ˣ) : ZMod 7) * 1 := h3
  rw [← h] at h4
  have h5 : Pointed.scalar ((forget (Pointed trivialPairing)).map
      ((inducedPivotal (Pointed trivialPairing)).pivotalIso
        (Pointed.charObj (b := trivialPairing) 1 chi chi_add)).hom) = 1 := hP ⟨1⟩
  rw [h5] at h4
  revert h4
  decide

/-- On the centre of the pointed category of `ℤ/3` over `ℤ/7`, the pivotal structure induced
from the character `chi` is not the one induced from the trivial character: at the object given
by the element `1` and the trivial character the first is the scalar `2` and the second the
scalar `1`.  At the unit object of the centre both are the scalar `1`. -/
theorem inducedPivotal_pivotalOfCharacter_chi_ne :
    @inducedPivotal (Pointed trivialPairing) _ _ _ (Pointed.pivotalOfCharacter chi chi_add) ≠
        @inducedPivotal (Pointed trivialPairing) _ _ _
          (Pointed.pivotalOfCharacter (fun _ => 1) (fun _ _ => (mul_one 1).symm)) ∧
      Pointed.scalar ((forget (Pointed trivialPairing)).map
        ((@inducedPivotal (Pointed trivialPairing) _ _ _
          (Pointed.pivotalOfCharacter chi chi_add)).pivotalIso
            (𝟙_ (DrinfeldCenter (Pointed trivialPairing)))).hom) = 1 ∧
      Pointed.scalar ((forget (Pointed trivialPairing)).map
        ((@inducedPivotal (Pointed trivialPairing) _ _ _
          (Pointed.pivotalOfCharacter (fun _ => 1) (fun _ _ => (mul_one 1).symm))).pivotalIso
            (𝟙_ (DrinfeldCenter (Pointed trivialPairing)))).hom) = 1 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have e := congrFun ((inducedPivotal_pivotalOfCharacter_eq_iff _ _ _ _).1 h) 1
    revert e
    decide
  · exact (Pointed.scalar_pivotalIso_hom chi chi_add (𝟙_ (Pointed trivialPairing))).trans
      (by decide)
  · exact (Pointed.scalar_pivotalIso_hom (fun _ => 1) (fun _ _ => (mul_one 1).symm)
      (𝟙_ (Pointed trivialPairing))).trans Units.val_one

end CyclicGroup

end InducedPivotalSanity

end TensorCat
