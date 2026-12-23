/-
The pivotalization of a multifusion category.
-/
import Canon.Lemmas.TensorCat.DoubleDualPairing
import Canon.Lemmas.TensorCat.FourthDualMultifusion
import Canon.TensorCat.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# The pivotalization of a multifusion category

A multifusion category `C` over an algebraically closed field `k` has a canonical isomorphism
`g` of tensor functors from the identity functor to the fourth dual `X ↦ Xᘁᘁᘁᘁ`. The
pivotalization of `C` is the monoidal category of the pairs `(X, ψ)` of an object `X` of `C` and
an isomorphism `ψ : X ≅ Xᘁᘁ` with `ψᘁᘁ ∘ ψ = g_X`. Etingof, Gelaki, Nikshych and Ostrik introduce
it as the equivariantization for the action of the group with two elements by the double dual,
and describe it by these pairs; the description by pairs is the definition here.

## Main definitions

* `TensorCat.pivotalization.canonicalIso k C`: the canonical isomorphism `g` of a multifusion
  category `C` over an algebraically closed field `k`, the only isomorphism of tensor functors
  from the identity to the fourth dual with the property
  `TensorCat.pivotalization.IsCanonical k`: on a simple object `X` it is `aᘁᘁ ∘ a` for the
  isomorphisms `a : X ≅ Xᘁᘁ` whose two quantum traces have the same scalar.
* `TensorCat.pivotalization k C`: the type of the pairs for this `g`, with its category structure
  and its monoidal structure.

The construction is carried out for every isomorphism `g` of tensor functors from the identity
to the fourth dual, in any monoidal category with right duals: these isomorphisms form the type
`TensorCat.pivotalization.FourthDualIso C`, the pairs `(X, ψ)` with `ψᘁᘁ ∘ ψ = g_X` form the type
`TensorCat.pivotalization.Obj g`, and `TensorCat.pivotalization.of g` is this type with its
category structure `TensorCat.pivotalization.Obj.category` and its monoidal structure
`TensorCat.pivotalization.Obj.monoidalCategory`.

The duals are Mathlib's right duals `Xᘁ`, the left duals `X*` of Etingof, Gelaki, Nikshych and
Ostrik. In this file the dual of the unit object is the dual chosen by the right rigid
structure, as for every other object.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

attribute [local instance 2000] RightRigidCategory.rightDual

namespace pivotalization

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The isomorphisms of tensor functors from the identity functor of `C` to the fourth dual:
the families of isomorphisms `g_X : X ≅ Xᘁᘁᘁᘁ` that are natural in `X` and compatible with the
tensor product through the comparison `(X ⊗ Y)ᘁᘁᘁᘁ ⟶ Xᘁᘁᘁᘁ ⊗ Yᘁᘁᘁᘁ` of fourth duals. -/
abbrev FourthDualIso : Type (max u v) :=
  {iso : (X : C) → (X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)) //
    (∀ {X Y : C} (f : X ⟶ Y), f ≫ (iso Y).hom = (iso X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ) ∧
    ∀ X Y : C,
      (iso (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
          doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) =
        (iso X).hom ⊗ₘ (iso Y).hom}

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The objects of the pivotalization of `C` formed with an isomorphism `g` of tensor functors
from the identity functor to the fourth dual: the pairs `(X, ψ)` of an object `X` of `C` and an
isomorphism `ψ : X ≅ Xᘁᘁ` with its double dual such that `ψᘁᘁ ∘ ψ = g_X`. -/
def Obj (g : FourthDualIso C) : Type (max u v) :=
  (X : C) × {ψ : X ≅ ((Xᘁ : C)ᘁ : C) // ψ.hom ≫ (ψ.homᘁ)ᘁ = (g.1 X).hom}

namespace Obj

variable {g : FourthDualIso C}

/-- The underlying object `X` of an object `(X, ψ)` of the pivotalization. -/
abbrev obj (X : Obj g) : C :=
  X.1

/-- The isomorphism `ψ` of an object `(X, ψ)` of the pivotalization with the double dual of
`X`. -/
abbrev iso (X : Obj g) : X.obj ≅ ((X.objᘁ : C)ᘁ : C) :=
  X.2.1

/-- The isomorphism `ψ` of an object `(X, ψ)` is a square root of the component of `g` at
`X`. -/
theorem comp_eq (X : Obj g) : X.iso.hom ≫ (X.iso.homᘁ)ᘁ = (g.1 X.obj).hom :=
  X.2.2

/-- The condition on a morphism `h : X ⟶ Y` of `C` to be a morphism `(X, ψ) ⟶ (Y, φ)` of the
pivotalization: `φ ∘ h = hᘁᘁ ∘ ψ`. -/
def IsHom (X Y : Obj g) (h : X.obj ⟶ Y.obj) : Prop :=
  h ≫ Y.iso.hom = X.iso.hom ≫ (hᘁ)ᘁ

/-- The morphisms `(X, ψ) ⟶ (Y, φ)` of the pivotalization: the morphisms `h : X ⟶ Y` of `C` with
`φ ∘ h = hᘁᘁ ∘ ψ`. -/
def Hom (X Y : Obj g) : Type v :=
  {h : X.obj ⟶ Y.obj // IsHom X Y h}

/-- The identity of `X` is a morphism `(X, ψ) ⟶ (X, ψ)` of the pivotalization. -/
theorem isHom_id (X : Obj g) : IsHom X X (𝟙 X.obj) := by
  unfold IsHom
  rw [doubleDual_id, Category.id_comp, Category.comp_id]

/-- The composite of two morphisms of the pivotalization is a morphism of the
pivotalization. -/
theorem isHom_comp {X Y Z : Obj g} {f : X.obj ⟶ Y.obj} {h : Y.obj ⟶ Z.obj} (hf : IsHom X Y f)
    (hh : IsHom Y Z h) : IsHom X Z (f ≫ h) := by
  unfold IsHom at hf hh ⊢
  rw [doubleDual_comp, Category.assoc, hh, ← Category.assoc, hf, Category.assoc]

/-- The inverse of an isomorphism of `C` that is a morphism of the pivotalization is a morphism
of the pivotalization. -/
theorem isHom_inv {X Y : Obj g} (e : X.obj ≅ Y.obj) (h : IsHom X Y e.hom) : IsHom Y X e.inv :=
  inv_comp_eq_comp_doubleDual_inv e h

/-- The category structure of the pivotalization: morphisms are composed in `C`. -/
instance category : Category.{v} (Obj g) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, isHom_id X⟩
  comp f h := ⟨f.1 ≫ h.1, isHom_comp f.2 h.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f h l := Subtype.ext (Category.assoc f.1 h.1 l.1)

/-- An isomorphism of the underlying objects that commutes with the isomorphisms with the
double duals is an isomorphism of the pivotalization. -/
def isoMk {X Y : Obj g} (e : X.obj ≅ Y.obj) (h : IsHom X Y e.hom) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, isHom_inv e h⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- The isomorphism of the tensor product of two objects of the pivotalization is a square root
of the component of `g` at `X ⊗ Y`. -/
theorem tensor_comp_eq (X Y : Obj g) :
    ((X.iso ⊗ᵢ Y.iso) ≪≫ (asIso (doubleDualTensorHom X.obj Y.obj)).symm).hom ≫
        ((((X.iso ⊗ᵢ Y.iso) ≪≫ (asIso (doubleDualTensorHom X.obj Y.obj)).symm).hom)ᘁ)ᘁ =
      (g.1 (X.obj ⊗ Y.obj)).hom :=
  tensorHom_comp_inv_doubleDualTensorHom_comp_doubleDual g.2.2 X.comp_eq Y.comp_eq

/-- The comparison `𝟙 ≅ 𝟙ᘁᘁ` is a square root of the component at the unit object of every
isomorphism of tensor functors from the identity functor to the fourth dual. -/
theorem unit_comp_eq (g : FourthDualIso C) :
    (doubleDualUnitIso C).symm.hom ≫ (((doubleDualUnitIso C).symm.hom)ᘁ)ᘁ = (g.1 (𝟙_ C)).hom :=
  comp_doubleDual_eq_of_left_unitality g.2.1 g.2.2 (doubleDualUnitIso C).symm
    (doubleDualTensorHom_left_unitality rfl)

/-- The tensor product of two objects of the pivotalization: `(X, ψ) ⊗ (Y, φ)` is `X ⊗ Y` with
the isomorphism `ψ ⊗ φ : X ⊗ Y ≅ Xᘁᘁ ⊗ Yᘁᘁ` followed by the inverse of the comparison
`(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` of double duals. -/
noncomputable def tensorObj (X Y : Obj g) : Obj g :=
  ⟨X.obj ⊗ Y.obj, (X.iso ⊗ᵢ Y.iso) ≪≫ (asIso (doubleDualTensorHom X.obj Y.obj)).symm,
    tensor_comp_eq X Y⟩

/-- The unit object of the pivotalization: the unit object of `C` with the comparison
`𝟙 ≅ 𝟙ᘁᘁ` of the unit object with its double dual. -/
def tensorUnit : Obj g :=
  ⟨𝟙_ C, (doubleDualUnitIso C).symm, unit_comp_eq g⟩

/-- The tensor product of an object with a morphism of the pivotalization is a morphism of the
pivotalization. -/
theorem isHom_whiskerLeft (X : Obj g) {Y Z : Obj g} {f : Y.obj ⟶ Z.obj} (hf : IsHom Y Z f) :
    IsHom (tensorObj X Y) (tensorObj X Z) (X.obj ◁ f) :=
  whiskerLeft_comp_tensorHom_comp_inv_doubleDualTensorHom X.iso.hom hf

/-- The tensor product of a morphism of the pivotalization with an object is a morphism of the
pivotalization. -/
theorem isHom_whiskerRight {X Y : Obj g} {f : X.obj ⟶ Y.obj} (hf : IsHom X Y f) (Z : Obj g) :
    IsHom (tensorObj X Z) (tensorObj Y Z) (f ▷ Z.obj) :=
  whiskerRight_comp_tensorHom_comp_inv_doubleDualTensorHom hf Z.iso.hom

/-- The tensor product of two morphisms of the pivotalization is a morphism of the
pivotalization. -/
theorem isHom_tensorHom {X₁ Y₁ X₂ Y₂ : Obj g} {f : X₁.obj ⟶ Y₁.obj} {h : X₂.obj ⟶ Y₂.obj}
    (hf : IsHom X₁ Y₁ f) (hh : IsHom X₂ Y₂ h) :
    IsHom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂) (f ⊗ₘ h) :=
  tensorHom_comp_tensorHom_comp_inv_doubleDualTensorHom hf hh

/-- The associator of `C` is a morphism of the pivotalization. -/
theorem isHom_associator (X Y Z : Obj g) :
    IsHom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
      (α_ X.obj Y.obj Z.obj).hom :=
  associator_hom_comp_tensorHom_comp_inv_doubleDualTensorHom X.iso.hom Y.iso.hom Z.iso.hom

/-- The left unitor of `C` is a morphism of the pivotalization. -/
theorem isHom_leftUnitor (X : Obj g) : IsHom (tensorObj tensorUnit X) X (λ_ X.obj).hom :=
  leftUnitor_hom_comp_eq_tensorHom_comp_inv_doubleDualTensorHom (doubleDualUnitIso C).symm
    (doubleDualTensorHom_left_unitality rfl) X.iso.hom

/-- The right unitor of `C` is a morphism of the pivotalization. -/
theorem isHom_rightUnitor (X : Obj g) : IsHom (tensorObj X tensorUnit) X (ρ_ X.obj).hom :=
  rightUnitor_hom_comp_eq_tensorHom_comp_inv_doubleDualTensorHom (doubleDualUnitIso C).symm
    (doubleDualTensorHom_right_unitality rfl) X.iso.hom

/-- The monoidal structure of the pivotalization: the tensor product of objects is `tensorObj`,
the unit object is `tensorUnit`, and the tensor products of morphisms, the associators and the
unitors are those of `C`. -/
noncomputable instance monoidalCategory : MonoidalCategory (Obj g) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := ⟨X.obj ◁ f.1, isHom_whiskerLeft X f.2⟩
  whiskerRight f Y := ⟨f.1 ▷ Y.obj, isHom_whiskerRight f.2 Y⟩
  tensorHom f h := ⟨f.1 ⊗ₘ h.1, isHom_tensorHom f.2 h.2⟩
  tensorUnit := tensorUnit
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) (isHom_associator X Y Z)
  leftUnitor X := isoMk (λ_ X.obj) (isHom_leftUnitor X)
  rightUnitor X := isoMk (ρ_ X.obj) (isHom_rightUnitor X)
  tensorHom_def f h := Subtype.ext (MonoidalCategory.tensorHom_def f.1 h.1)
  id_tensorHom_id X Y := Subtype.ext (MonoidalCategory.id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ h₁ h₂ :=
    Subtype.ext (MonoidalCategory.tensorHom_comp_tensorHom f₁.1 f₂.1 h₁.1 h₂.1)
  whiskerLeft_id X Y := Subtype.ext (MonoidalCategory.whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := Subtype.ext (MonoidalCategory.id_whiskerRight X.obj Y.obj)
  associator_naturality f₁ f₂ f₃ :=
    Subtype.ext (MonoidalCategory.associator_naturality f₁.1 f₂.1 f₃.1)
  leftUnitor_naturality f := Subtype.ext (MonoidalCategory.leftUnitor_naturality f.1)
  rightUnitor_naturality f := Subtype.ext (MonoidalCategory.rightUnitor_naturality f.1)
  pentagon W X Y Z := Subtype.ext (MonoidalCategory.pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := Subtype.ext (MonoidalCategory.triangle X.obj Y.obj)

end Obj

/-- The pivotalization of `C` formed with an isomorphism `g` of tensor functors from the identity
functor of `C` to the fourth dual: the type of the pairs `(X, ψ)` with `ψᘁᘁ ∘ ψ = g_X`, with its
category structure and its monoidal structure. -/
@[reducible]
noncomputable def of (g : FourthDualIso C) :
    (T : Type (max u v)) × (_ : Category.{v} T) × MonoidalCategory T :=
  ⟨Obj g, Obj.category, Obj.monoidalCategory⟩

/-- The category structure of the pivotalization formed with `g`. -/
noncomputable instance ofCategory (g : FourthDualIso C) : Category.{v} (of g).1 :=
  (of g).2.1

/-- The monoidal structure of the pivotalization formed with `g`. -/
noncomputable instance ofMonoidalCategory (g : FourthDualIso C) :
    MonoidalCategory (of g).1 :=
  (of g).2.2

section Canonical

/-- The property of an isomorphism `g` of tensor functors from the identity to the fourth dual
of a linear category over `k` that singles out the canonical one of a multifusion category: on
every simple object `X`, the component `g_X` is `aᘁᘁ ∘ a` for each isomorphism `a : X ≅ Xᘁᘁ`
whose two quantum traces have the same scalar. The two quantum traces of `a` are the loop
`𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙` of `a` and the same loop of the dual `Xᘁ ⟶ Xᘁᘁᘁ` of `a⁻¹`; they are
endomorphisms of the unit object, and the scalar of an endomorphism `f` of the unit object is
the trace of the linear map `e ↦ e ≫ f` of the endomorphisms of the unit object. When the unit
object is simple, `f` is this scalar times the identity; in general the unit object is a direct
sum of simple objects `𝟙ᵢ`, the two traces are multiples `c • id` of the identities of two of
them, and the scalar of such a multiple is `c`. -/
def IsCanonical (k : Type w) [Field k] [Preadditive C] [Linear k C] (g : FourthDualIso C) :
    Prop :=
  ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
    LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB a.hom)) =
        LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB (a.invᘁ))) →
      (g.1 X).hom = a.hom ≫ (a.homᘁ)ᘁ

end Canonical

section CanonicalIso

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C]

/-- A multifusion category over an algebraically closed field has exactly one canonical
isomorphism of tensor functors from the identity functor to the fourth dual (Etingof, Nikshych
and Ostrik for fusion categories; the unit object need not be simple). -/
theorem existsUnique_isCanonical : ∃! g : FourthDualIso C, IsCanonical k g := by
  obtain ⟨g, hn, ht, hs⟩ := exists_natural_tensor_iso_fourthDual_of_isMultifusion (C := C) k
  refine ⟨⟨g, hn, ht⟩, fun X _ a ha => hs X a ha, fun g' hg' => ?_⟩
  exact Subtype.ext (funext fun V => Iso.ext
    (hom_eq_of_natural_of_simple_of_isMultifusion k g'.2.1 (fun X _ a ha => hg' X a ha) hn
      (fun X _ a ha => hs X a ha) V))

/-- The canonical isomorphism of tensor functors from the identity functor of a multifusion
category over an algebraically closed field to the fourth dual: the only one with the property
`TensorCat.pivotalization.IsCanonical k`. -/
noncomputable def canonicalIso : FourthDualIso C :=
  (existsUnique_isCanonical k C).choose

/-- The canonical isomorphism is canonical. -/
theorem isCanonical_canonicalIso : IsCanonical k (canonicalIso k C) :=
  (existsUnique_isCanonical k C).choose_spec.1

/-- The canonical isomorphism is the only one that is canonical. -/
theorem eq_canonicalIso {g : FourthDualIso C} (hg : IsCanonical k g) : g = canonicalIso k C :=
  (existsUnique_isCanonical k C).unique hg (isCanonical_canonicalIso k C)

end CanonicalIso

end pivotalization

/-- The pivotalization of a multifusion category `C` over an algebraically closed field `k`: the
monoidal category of the pairs `(X, ψ)` of an object `X` of `C` and an isomorphism `ψ : X ≅ Xᘁᘁ`
such that `ψᘁᘁ ∘ ψ = g_X`, where `g` is the canonical isomorphism
`TensorCat.pivotalization.canonicalIso` of tensor functors from the identity functor of `C` to
the fourth dual.  The morphisms `(X, ψ) ⟶ (Y, φ)` are the morphisms `h : X ⟶ Y` of `C` with
`φ ∘ h = hᘁᘁ ∘ ψ`, composed as in `C`; the tensor product is that of `C` on objects and morphisms,
the isomorphism of `(X, ψ) ⊗ (Y, φ)` being `ψ ⊗ φ` read through the comparison
`(X ⊗ Y)ᘁᘁ ≅ Xᘁᘁ ⊗ Yᘁᘁ` of double duals, and the unit object is that of `C` with the comparison
`𝟙 ≅ 𝟙ᘁᘁ`.

See more: egno-tensor-categories p.197
See more: egno-tensor-categories p.198
See more: egno-tensor-categories p.197
See more: egno-tensor-categories p.198
Convention: `k` is algebraically closed, as throughout the source's theory of multifusion categories; canonical is read as natural, monoidal and with `g_X = aᘁᘁ ∘ a` on simple `X` whenever the scalars of the two quantum traces of `a` agree, which exactly one `g` is; `X*` is `Xᘁ`; the value is the tuple of type, category, monoidal structure. -/
@[reducible]
noncomputable def pivotalization (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsMultifusion k C] : (T : Type (max u v)) × (_ : Category.{v} T) × MonoidalCategory T :=
  pivotalization.of (pivotalization.canonicalIso k C)

namespace pivotalization

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C]

/-- The category structure of the pivotalization. -/
noncomputable instance category : Category.{v} (pivotalization k C).1 :=
  (pivotalization k C).2.1

/-- The monoidal structure of the pivotalization. -/
noncomputable instance monoidalCategory : MonoidalCategory (pivotalization k C).1 :=
  (pivotalization k C).2.2

end pivotalization

end TensorCat
