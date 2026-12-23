/-
The canonical isomorphism with the fourth dual and the pivotal cover of a fusion category.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Pivotal
import Canon.Lemmas.TensorCat.FourthDual
import Canon.Lemmas.TensorCat.FourthDualExistence
import Canon.Lemmas.TensorCat.DoubleDualMonoidal
import Canon.Lemmas.TensorCat.DoubleDualPairing

/-!
# The pivotal cover of a fusion category

Every object `V` of a fusion category over an algebraically closed field is isomorphic to its
fourth dual by a canonical isomorphism `g_V`, natural and monoidal in `V`. The pivotal cover
(pivotalization, spherical extension) of the category has as objects the pairs `(V, ψ)` of an
object `V` and an isomorphism `ψ : V ≅ Vᘁᘁ` with `ψᘁᘁ ∘ ψ = g_V`; its morphisms are the
morphisms of the underlying objects that commute with the isomorphisms, and the tensor product
of `(V, ψ)` and `(W, φ)` is `V ⊗ W` with `ψ ⊗ φ`, read through the comparison
`(V ⊗ W)ᘁᘁ ≅ Vᘁᘁ ⊗ Wᘁᘁ`. The dual of `(V, ψ)` is `(Vᘁ, (ψᘁ)⁻¹)`, with the evaluation and the
coevaluation of `V`, and the isomorphisms `ψ` are a pivotal structure on the cover.

The isomorphism `g` is that of Etingof, Nikshych and Ostrik. Their canonical algebra, the sum of the
objects `X ⊠ *X` over the simple objects `X`, is as a module over itself isomorphic to its dual, in
one way up to a scalar. Such an isomorphism amounts to isomorphisms `t_X : X ≅ Xᘁᘁ`, natural in `X`,
with one and the same quantum trace at all simple objects. It identifies the dual of the algebra
with the double dual as well, and both steps together give `g_X = ((t_{Xᘁ})⁻¹)ᘁ ∘ t_X`.

## Main definitions

* `TensorCat.canonicalFourthDual k C`: the canonical isomorphism of a fusion category `C` over
  an algebraically closed field `k`, a family of isomorphisms `g_X : X ≅ Xᘁᘁᘁᘁ`; with its
  properties it is the element `TensorCat.canonicalFourthDual.family k C` of
  `TensorCat.canonicalFourthDual.Family C`, the families of isomorphisms with the properties
  that single it out.
* `TensorCat.PivotalCover k C`: the pivotal cover, a linear monoidal category with right duals
  and a canonical pivotal structure.

The construction is carried out for every family `g` of isomorphisms with those properties:
the pairs `(V, ψ)` with `ψᘁᘁ ∘ ψ = g_V` are `TensorCat.PivotalCover.Obj g`, and this type with
its category structure, its additive and linear structures, its monoidal structure, its right
duals and its pivotal structure is `TensorCat.PivotalCover.bundle k g`. The pivotal cover
`PivotalCover k C` is the bundle of the canonical isomorphism: its type of objects is
`(PivotalCover k C).1`, whose category structure, additive structure, linear structure,
monoidal structure and right duals are the next components of the bundle, and whose canonical
pivotal structure is the last one.

The duals are Mathlib's right duals `Xᘁ`, which are the left duals `X*` of Etingof, Gelaki,
Nikshych and Ostrik; the dual of a morphism `f` is `fᘁ`. Mathlib makes the unit object its own
dual by an instance of higher priority than the chosen duals of a rigid category; for the unit
object of the cover the chosen duals are given the higher priority, so that `𝟙ᘁ` is the chosen
dual, as for every other object.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The canonical isomorphisms between the identity functor and the fourth dual: the families of
isomorphisms `g_X : X ≅ Xᘁᘁᘁᘁ` that are natural in `X`, compatible with the tensor product through
the comparison `(X ⊗ Y)ᘁᘁᘁᘁ ⟶ Xᘁᘁᘁᘁ ⊗ Yᘁᘁᘁᘁ` of fourth duals, and composed of a natural family of
isomorphisms `t_X : X ≅ Xᘁᘁ`, normalised on simple objects by the quantum trace `1`, and of the
inverse of its dual: `g_X = ((t_{Xᘁ})⁻¹)ᘁ ∘ t_X`. -/
abbrev canonicalFourthDual.Family : Type (max u v) :=
  {iso : (X : C) → (X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)) //
    (∀ {X Y : C} (f : X ⟶ Y), f ≫ (iso Y).hom = (iso X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ) ∧
    (∀ X Y : C,
      (iso (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
          doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) =
        (iso X).hom ⊗ₘ (iso Y).hom) ∧
    ∃ t : (X : C) → (X ≅ ((Xᘁ : C)ᘁ : C)),
      (∀ {X Y : C} (f : X ⟶ Y), f ≫ (t Y).hom = (t X).hom ≫ (fᘁ)ᘁ) ∧
      (∀ (X : C) [Simple X], quantumTraceB (t X).hom = 𝟙 (𝟙_ C)) ∧
      ∀ X : C, (iso X).hom = (t X).hom ≫ ((t (Xᘁ : C)).inv)ᘁ}

namespace canonicalFourthDual.Family

variable {C}

/-- The component `g_X : X ≅ Xᘁᘁᘁᘁ`. -/
abbrev iso (g : canonicalFourthDual.Family C) (X : C) : X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) :=
  g.1 X

/-- The components are natural. -/
theorem naturality (g : canonicalFourthDual.Family C) {X Y : C} (f : X ⟶ Y) :
    f ≫ (g.iso Y).hom = (g.iso X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ :=
  g.2.1 f

/-- The components are compatible with the tensor product. -/
theorem tensor (g : canonicalFourthDual.Family C) (X Y : C) :
    (g.iso (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
        doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) =
      (g.iso X).hom ⊗ₘ (g.iso Y).hom :=
  g.2.2.1 X Y

end canonicalFourthDual.Family

end

/-- The canonical isomorphisms between the identity functor and the fourth dual of a fusion
category `C` over an algebraically closed field `k`: the families of
`TensorCat.canonicalFourthDual.Family C`. The type names the field `k` as well, which
`TensorCat.canonicalFourthDual.FamilyOver.simple` needs. -/
abbrev canonicalFourthDual.FamilyOver (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] : Type (max u v) :=
  canonicalFourthDual.Family C

/-- A fusion category over an algebraically closed field has a canonical isomorphism between
the identity functor and the fourth dual (Etingof, Nikshych, Ostrik, Theorem 2.6). -/
theorem nonempty_canonicalFourthDual (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] : Nonempty (canonicalFourthDual.FamilyOver k C) := by
  obtain ⟨g, hn, hm, hs⟩ := exists_natural_tensor_iso_fourthDual (C := C) k
  obtain ⟨t, ht, ht1⟩ := exists_natural_iso_quantumTrace_eq_one (C := C) k
  exact ⟨⟨g, hn, hm, t, ht, ht1, fun X => hom_eq_comp_mate_inv k hn hs ht ht1 X⟩⟩

/-- In a fusion category over an algebraically closed field, the component of a canonical
isomorphism at a simple object `X` is `aᘁᘁ ∘ a` for every isomorphism `a : X ≅ Xᘁᘁ` whose quantum
trace equals the quantum trace of the dual of its inverse. -/
theorem canonicalFourthDual.FamilyOver.simple {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] (g : canonicalFourthDual.FamilyOver k C) (X : C) [Simple X]
    (a : X ≅ ((Xᘁ : C)ᘁ : C)) (h : quantumTraceB a.hom = quantumTraceB (a.invᘁ)) :
    (g.iso X).hom = a.hom ≫ (a.homᘁ)ᘁ := by
  have : Simple (Xᘁ : C) := IsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
  obtain ⟨t, -, ht, hg⟩ := g.2.2.2
  rw [hg X, comp_mate_inv_eq_comp_doubleMate k (t X) (t (Xᘁ : C)) (ht X) (ht _) a h]

/-- A family of isomorphisms with the properties of `TensorCat.canonicalFourthDual.Family`, taken
by choice: a fusion category over an algebraically closed field has one. -/
noncomputable def canonicalFourthDual.chosen (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] : canonicalFourthDual.FamilyOver k C :=
  Classical.choice (nonempty_canonicalFourthDual k C)

/-- The canonical isomorphism between the identity functor and the fourth dual of a fusion
category over an algebraically closed field: the isomorphisms `g_X : X ≅ Xᘁᘁᘁᘁ` with the
properties of `TensorCat.canonicalFourthDual.Family`, which exist by a theorem of Etingof, Nikshych
and Ostrik; `canonicalFourthDual k C X` is the component `g_X`.

See more: dgno-braided-fusion-i p.10
See more: egno-tensor-categories p.197
Convention: canonical is read as natural, monoidal and normalised on simple objects, which is how Etingof, Nikshych and Ostrik single it out; the isomorphism is taken by choice among those, and a fusion category over an algebraically closed field has exactly one. -/
noncomputable def canonicalFourthDual (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] (X : C) : X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) :=
  (canonicalFourthDual.chosen k C).iso X

/-- The canonical isomorphism `TensorCat.canonicalFourthDual k C` with its properties: it is
natural, compatible with the tensor product and normalised on simple objects. -/
noncomputable def canonicalFourthDual.family (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] : canonicalFourthDual.FamilyOver k C :=
  ⟨canonicalFourthDual k C, (canonicalFourthDual.chosen k C).2⟩

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C]

namespace PivotalCover

/-- The objects of the pivotal cover of `C` formed with a family `g` of isomorphisms with the
fourth dual: the pairs `(V, ψ)` of an object `V` of `C` and an isomorphism `ψ : V ≅ Vᘁᘁ` such
that `ψᘁᘁ ∘ ψ = g_V`. -/
def Obj (g : canonicalFourthDual.Family C) : Type (max u v) :=
  (V : C) × {ψ : V ≅ ((Vᘁ : C)ᘁ : C) // ψ.hom ≫ (ψ.homᘁ)ᘁ = (g.iso V).hom}

attribute [local instance 2000] RightRigidCategory.rightDual

variable (C) in
/-- The canonical isomorphism `𝟙 ≅ 𝟙ᘁᘁ` of the unit object with its double dual: the comparison
`𝟙 ≅ 𝟙ᘁ` of the two duals `𝟙` and `𝟙ᘁ` of the unit object, followed by the dual of its
inverse. -/
def unitIso : 𝟙_ C ≅ (((𝟙_ C)ᘁ : C)ᘁ : C) where
  hom := (rightDualIso exactPairingUnit HasRightDual.exact).hom ≫
    ((rightDualIso exactPairingUnit HasRightDual.exact).inv)ᘁ
  inv := ((rightDualIso exactPairingUnit HasRightDual.exact).hom)ᘁ ≫
    (rightDualIso exactPairingUnit HasRightDual.exact).inv
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (rightAdjointMate _), ← comp_rightAdjointMate,
      Iso.hom_inv_id, rightAdjointMate_id, Category.id_comp, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate, Iso.inv_hom_id,
      rightAdjointMate_id]

namespace Obj

variable {g : canonicalFourthDual.Family C}

/-- The object `(V, ψ)` of the pivotal cover. -/
abbrev mk (V : C) (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) (h : ψ.hom ≫ (ψ.homᘁ)ᘁ = (g.iso V).hom) : Obj g :=
  ⟨V, ψ, h⟩

/-- The underlying object `V` of an object `(V, ψ)` of the pivotal cover. -/
abbrev obj (X : Obj g) : C :=
  X.1

/-- The isomorphism `ψ` of an object `(V, ψ)` of the pivotal cover with the double dual of
`V`. -/
abbrev iso (X : Obj g) : X.obj ≅ ((X.objᘁ : C)ᘁ : C) :=
  X.2.1

theorem comp_eq (X : Obj g) : X.iso.hom ≫ (X.iso.homᘁ)ᘁ = (g.iso X.obj).hom :=
  X.2.2

/-- The category structure of the pivotal cover: a morphism `(V, ψ) ⟶ (W, φ)` is a morphism
`f : V ⟶ W` of `C` with `φ ∘ f = fᘁᘁ ∘ ψ`. -/
instance category : Category.{v} (Obj g) where
  Hom X Y := {f : X.obj ⟶ Y.obj // f ≫ Y.iso.hom = X.iso.hom ≫ (fᘁ)ᘁ}
  id X := ⟨𝟙 X.obj, by rw [rightAdjointMate_id, rightAdjointMate_id, Category.id_comp,
    Category.comp_id]⟩
  comp f h := ⟨f.1 ≫ h.1, by
    rw [Category.assoc, h.2, ← Category.assoc, f.2, Category.assoc, comp_rightAdjointMate,
      comp_rightAdjointMate]⟩

theorem tensor_comp_eq (X Y : Obj g) :
    ((X.iso ⊗ᵢ Y.iso) ≪≫ (asIso (doubleDualTensorHom X.obj Y.obj)).symm).hom ≫
        ((((X.iso ⊗ᵢ Y.iso) ≪≫ (asIso (doubleDualTensorHom X.obj Y.obj)).symm).hom)ᘁ)ᘁ =
      (g.iso (X.obj ⊗ Y.obj)).hom :=
  tensorHom_comp_inv_doubleDualTensorHom_comp_doubleDual g.tensor X.comp_eq Y.comp_eq

/-- The tensor product of two objects of the pivotal cover: `(V, ψ) ⊗ (W, φ)` is `V ⊗ W` with
the isomorphism `ψ ⊗ φ : V ⊗ W ≅ Vᘁᘁ ⊗ Wᘁᘁ` followed by the inverse of the comparison
`(V ⊗ W)ᘁᘁ ⟶ Vᘁᘁ ⊗ Wᘁᘁ` of double duals. -/
noncomputable def tensorObj (X Y : Obj g) : Obj g :=
  mk (X.obj ⊗ Y.obj) ((X.iso ⊗ᵢ Y.iso) ≪≫ (asIso (doubleDualTensorHom X.obj Y.obj)).symm)
    (tensor_comp_eq X Y)

theorem unit_comp_eq (g : canonicalFourthDual.Family C) :
    (unitIso C).hom ≫ (((unitIso C).hom)ᘁ)ᘁ = (g.iso (𝟙_ C)).hom :=
  comp_doubleDual_eq_of_left_unitality g.naturality g.tensor (unitIso C)
    (doubleDualTensorHom_left_unitality rfl)

/-- The unit object of the pivotal cover: the unit object of `C` with the canonical isomorphism
with its double dual. -/
def tensorUnit : Obj g :=
  mk (𝟙_ C) (unitIso C) (unit_comp_eq g)

theorem tensorHom_comp {X₁ Y₁ X₂ Y₂ : Obj g} (f : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂) :
    (f.1 ⊗ₘ h.1) ≫ (tensorObj Y₁ Y₂).iso.hom =
      (tensorObj X₁ X₂).iso.hom ≫ ((f.1 ⊗ₘ h.1)ᘁ)ᘁ :=
  tensorHom_comp_tensorHom_comp_inv_doubleDualTensorHom f.2 h.2

/-- The monoidal structure of the pivotal cover: the tensor product of objects is `tensorObj`,
the unit object is `tensorUnit`, and the tensor products of morphisms, the associators and the
unitors are those of `C`. -/
noncomputable instance monoidalCategory : MonoidalCategory (Obj g) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f :=
    ⟨X.obj ◁ f.1, whiskerLeft_comp_tensorHom_comp_inv_doubleDualTensorHom X.iso.hom f.2⟩
  whiskerRight f Y :=
    ⟨f.1 ▷ Y.obj, whiskerRight_comp_tensorHom_comp_inv_doubleDualTensorHom f.2 Y.iso.hom⟩
  tensorHom f h := ⟨f.1 ⊗ₘ h.1, tensorHom_comp f h⟩
  tensorUnit := tensorUnit
  associator X Y Z :=
    { hom := ⟨(α_ X.obj Y.obj Z.obj).hom,
        associator_hom_comp_tensorHom_comp_inv_doubleDualTensorHom X.iso.hom Y.iso.hom
          Z.iso.hom⟩
      inv := ⟨(α_ X.obj Y.obj Z.obj).inv,
        inv_comp_eq_comp_doubleDual_inv (α_ X.obj Y.obj Z.obj)
          (associator_hom_comp_tensorHom_comp_inv_doubleDualTensorHom X.iso.hom Y.iso.hom
            Z.iso.hom)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  leftUnitor X :=
    { hom := ⟨(λ_ X.obj).hom,
        leftUnitor_hom_comp_eq_tensorHom_comp_inv_doubleDualTensorHom (unitIso C)
          (doubleDualTensorHom_left_unitality rfl) X.iso.hom⟩
      inv := ⟨(λ_ X.obj).inv, inv_comp_eq_comp_doubleDual_inv (λ_ X.obj)
        (leftUnitor_hom_comp_eq_tensorHom_comp_inv_doubleDualTensorHom (unitIso C)
          (doubleDualTensorHom_left_unitality rfl) X.iso.hom)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  rightUnitor X :=
    { hom := ⟨(ρ_ X.obj).hom,
        rightUnitor_hom_comp_eq_tensorHom_comp_inv_doubleDualTensorHom (unitIso C)
          (doubleDualTensorHom_right_unitality rfl) X.iso.hom⟩
      inv := ⟨(ρ_ X.obj).inv, inv_comp_eq_comp_doubleDual_inv (ρ_ X.obj)
        (rightUnitor_hom_comp_eq_tensorHom_comp_inv_doubleDualTensorHom (unitIso C)
          (doubleDualTensorHom_right_unitality rfl) X.iso.hom)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  tensorHom_def f h := Subtype.ext (MonoidalCategory.tensorHom_def f.1 h.1)
  id_tensorHom_id X Y := Subtype.ext (MonoidalCategory.id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    Subtype.ext (MonoidalCategory.tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id _ _ := Subtype.ext (MonoidalCategory.whiskerLeft_id _ _)
  id_whiskerRight _ _ := Subtype.ext (MonoidalCategory.id_whiskerRight _ _)
  associator_naturality f₁ f₂ f₃ :=
    Subtype.ext (MonoidalCategory.associator_naturality f₁.1 f₂.1 f₃.1)
  leftUnitor_naturality f := Subtype.ext (MonoidalCategory.leftUnitor_naturality f.1)
  rightUnitor_naturality f := Subtype.ext (MonoidalCategory.rightUnitor_naturality f.1)
  pentagon W X Y Z := Subtype.ext (MonoidalCategory.pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := Subtype.ext (MonoidalCategory.triangle X.obj Y.obj)

/-- The isomorphism `(ψᘁ)⁻¹ : Vᘁ ≅ Vᘁᘁᘁ` of the dual of an object `(V, ψ)` of the pivotal
cover. -/
def dualIso (X : Obj g) : (X.objᘁ : C) ≅ (((X.objᘁ : C)ᘁ : C)ᘁ : C) where
  hom := X.iso.invᘁ
  inv := X.iso.homᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, X.iso.hom_inv_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, X.iso.inv_hom_id, rightAdjointMate_id]

theorem dual_comp_eq (X : Obj g) :
    (dualIso X).hom ≫ (((dualIso X).hom)ᘁ)ᘁ = (g.iso (X.objᘁ : C)).hom :=
  rightAdjointMate_inv_comp_eq g.naturality g.tensor X.iso X.comp_eq

/-- The dual of an object of the pivotal cover: the dual of `(V, ψ)` is `(Vᘁ, (ψᘁ)⁻¹)`. -/
def dual (X : Obj g) : Obj g :=
  mk (X.objᘁ : C) (dualIso X) (dual_comp_eq X)

theorem coevaluation_comp (X : Obj g) :
    η_ X.obj (X.objᘁ : C) ≫ (tensorObj X (dual X)).iso.hom =
      (tensorUnit (g := g)).iso.hom ≫ ((η_ X.obj (X.objᘁ : C))ᘁ)ᘁ :=
  coevaluation_comp_tensorHom_comp_inv_doubleDualTensorHom X.iso

theorem evaluation_comp (X : Obj g) :
    ε_ X.obj (X.objᘁ : C) ≫ (tensorUnit (g := g)).iso.hom =
      (tensorObj (dual X) X).iso.hom ≫ ((ε_ X.obj (X.objᘁ : C))ᘁ)ᘁ :=
  evaluation_comp_doubleDualUnitIso_inv X.iso

/-- The object `(Vᘁ, (ψᘁ)⁻¹)` is a right dual of `(V, ψ)` in the pivotal cover: the
coevaluation and the evaluation are those of `V` in `C`. -/
noncomputable instance exactPairing (X : Obj g) : ExactPairing X (dual X) where
  coevaluation' := ⟨η_ X.obj (X.objᘁ : C), coevaluation_comp X⟩
  evaluation' := ⟨ε_ X.obj (X.objᘁ : C), evaluation_comp X⟩
  coevaluation_evaluation' := Subtype.ext
    (ExactPairing.coevaluation_evaluation' (X := X.obj) (Y := (X.objᘁ : C)))
  evaluation_coevaluation' := Subtype.ext
    (ExactPairing.evaluation_coevaluation' (X := X.obj) (Y := (X.objᘁ : C)))

/-- The pivotal cover has right duals: the chosen right dual of `(V, ψ)` is
`(Vᘁ, (ψᘁ)⁻¹)`. -/
noncomputable instance rightRigidCategory : RightRigidCategory (Obj g) where
  rightDual X := ⟨dual X⟩

theorem pivotalIso_inv_comp (X : Obj g) :
    X.iso.inv ≫ X.iso.hom = (dual (dual X)).iso.hom ≫ (X.iso.invᘁ)ᘁ := by
  change X.iso.inv ≫ X.iso.hom = (X.iso.homᘁ)ᘁ ≫ (X.iso.invᘁ)ᘁ
  rw [Iso.inv_hom_id, ← comp_rightAdjointMate, ← comp_rightAdjointMate, Iso.hom_inv_id,
    rightAdjointMate_id, rightAdjointMate_id]

theorem pivotalIso_tensor_val (X Y : Obj g) :
    (tensorObj X Y).iso.hom ≫ doubleDualTensorHom X.obj Y.obj = X.iso.hom ⊗ₘ Y.iso.hom := by
  change ((X.iso.hom ⊗ₘ Y.iso.hom) ≫ inv (doubleDualTensorHom X.obj Y.obj)) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The pivotal structure of the pivotal cover formed with `g`: at an object `(V, ψ)` it is the
isomorphism `ψ`, which is a morphism from `(V, ψ)` to its double dual `(Vᘁᘁ, ψᘁᘁ)`. -/
noncomputable instance pivotalCategory : PivotalCategoryB (Obj g) where
  pivotalIso X :=
    { hom := ⟨X.iso.hom, rfl⟩
      inv := ⟨X.iso.inv, pivotalIso_inv_comp X⟩
      hom_inv_id := Subtype.ext X.iso.hom_inv_id
      inv_hom_id := Subtype.ext X.iso.inv_hom_id }
  pivotalIso_naturality f := Subtype.ext f.2
  pivotalIso_tensor X Y := Subtype.ext (pivotalIso_tensor_val X Y)

/-- The pivotal isomorphism of the pivotal cover at `(V, ψ)`, read in `C`, is `ψ`. -/
theorem pivotalIso_hom_val (X : Obj g) : (PivotalCategoryB.pivotalIso X).hom.1 = X.iso.hom :=
  rfl

section Linear

variable [MonoidalPreadditive C]

/-- The morphisms `f : V ⟶ W` of `C` with `φ ∘ f = fᘁᘁ ∘ ψ`, the morphisms
`(V, ψ) ⟶ (W, φ)` of the pivotal cover, as an additive subgroup of the morphisms of `C`. -/
def homAddSubgroup (X Y : Obj g) : AddSubgroup (X.obj ⟶ Y.obj) :=
  AddMonoidHom.eqLocus (Preadditive.rightComp X.obj Y.iso.hom)
    ((Preadditive.leftComp (((Y.objᘁ : C)ᘁ : C)) X.iso.hom).comp
      (AddMonoidHom.mk' (fun f : X.obj ⟶ Y.obj => (fᘁ)ᘁ) fun a b => by
        rw [rightAdjointMate_add, rightAdjointMate_add]))

/-- The morphisms of the pivotal cover are the elements of the additive subgroup. -/
def homEquiv (X Y : Obj g) : (X ⟶ Y) ≃ homAddSubgroup X Y where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive structure of the pivotal cover: morphisms are added in `C`. -/
instance preadditive : Preadditive (Obj g) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The linear structure of the pivotal cover: morphisms are multiplied by scalars in `C`. -/
instance linear : Linear k (Obj g) where
  homModule X Y :=
    letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨r • f.1, by
      rw [Linear.smul_comp, f.2, CategoryTheory.rightAdjointMate_smul,
        CategoryTheory.rightAdjointMate_smul, Linear.comp_smul]⟩⟩
    Function.Injective.module k
      (⟨⟨fun f : X ⟶ Y => f.1, rfl⟩, fun _ _ => rfl⟩ : (X ⟶ Y) →+ (X.obj ⟶ Y.obj))
      (fun _ _ h => Subtype.ext h) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

/-- A scalar multiple of a morphism of the pivotal cover, read in `C`, is the scalar multiple of
the underlying morphism. -/
theorem smul_val {X Y : Obj g} (r : k) (f : X ⟶ Y) : (r • f).1 = r • f.1 :=
  rfl

end Linear

end Obj

/-- The pivotal cover formed with a family `g` of isomorphisms with the fourth dual, with all
its structures: the type of pairs `(V, ψ)`, its category structure, its additive structure and
its linear structure over `k`, its monoidal structure, its right duals and its pivotal
structure. -/
@[reducible]
noncomputable def bundle (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (g : canonicalFourthDual.Family C) :
    (T : Type (max u v)) × (_ : Category.{v} T) × (_ : Preadditive T) × (_ : Linear k T) ×
      (_ : MonoidalCategory T) × (_ : RightRigidCategory T) × PivotalCategoryB T :=
  ⟨Obj g, Obj.category, Obj.preadditive, Obj.linear k, Obj.monoidalCategory,
    Obj.rightRigidCategory, Obj.pivotalCategory⟩

end PivotalCover

end

/-- The pivotal cover (pivotalization, spherical extension) of a fusion category `C` over an
algebraically closed field `k`, with its canonical pivotal structure: the linear monoidal
category whose objects are the pairs `(V, ψ)` of an object `V` of `C` and an isomorphism
`ψ : V ≅ Vᘁᘁ` such that `ψᘁᘁ ∘ ψ = g_V`, where `g` is the canonical isomorphism of `C` with the
fourth dual, whose morphisms `(V, ψ) ⟶ (W, φ)` are the morphisms `f : V ⟶ W` of `C` with
`φ ∘ f = fᘁᘁ ∘ ψ`, added and multiplied by scalars as in `C`, and whose tensor product is that
of `C` on objects and morphisms, the isomorphism of `(V, ψ) ⊗ (W, φ)` being `ψ ⊗ φ` read through
the comparison `(V ⊗ W)ᘁᘁ ≅ Vᘁᘁ ⊗ Wᘁᘁ` of double duals. The dual of `(V, ψ)` is `(Vᘁ, (ψᘁ)⁻¹)`,
with the evaluation and the coevaluation of `V`, and the canonical pivotal structure at `(V, ψ)`
is the isomorphism `ψ`, which is a morphism from `(V, ψ)` to its double dual `(Vᘁᘁ, ψᘁᘁ)` in the
cover.

See more: dgno-braided-fusion-i p.10
See more: egno-tensor-categories p.198
Convention: the cover is the whole tuple: the type `(PivotalCover k C).1` of its objects, its category, additive, `k`-linear and monoidal structures, right duals and pivotal structure; `X*` is Mathlib's right dual `Xᘁ`; in characteristic `2`, outside the sources' setting, a simple object has one lift, not two. -/
noncomputable abbrev PivotalCover (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] :
    (T : Type (max u v)) × (_ : Category.{v} T) × (_ : Preadditive T) × (_ : Linear k T) ×
      (_ : MonoidalCategory T) × (_ : RightRigidCategory T) × PivotalCategoryB T :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  haveI := IsMultitensor.monoidalLinear (k := k) (C := C)
  PivotalCover.bundle k (canonicalFourthDual.family k C)

namespace PivotalCover

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

noncomputable instance category : Category.{v} (PivotalCover k C).1 :=
  (PivotalCover k C).2.1

noncomputable instance preadditive : Preadditive (PivotalCover k C).1 :=
  (PivotalCover k C).2.2.1

noncomputable instance linear : Linear k (PivotalCover k C).1 :=
  (PivotalCover k C).2.2.2.1

noncomputable instance monoidalCategory : MonoidalCategory (PivotalCover k C).1 :=
  (PivotalCover k C).2.2.2.2.1

noncomputable instance rightRigidCategory : RightRigidCategory (PivotalCover k C).1 :=
  (PivotalCover k C).2.2.2.2.2.1

end PivotalCover

end TensorCat
