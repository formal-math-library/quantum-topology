/-
Tests for the evaluation, multiplication and unit morphisms of internal Homs.
-/
import Canon.TensorCat.InternalHomOperations
import Canon.Lemmas.Ostrik.InternalHom
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests for the evaluation, multiplication and unit morphisms of internal Homs

Throughout, `h` is a family of internal Homs, one for every pair of objects, and the three
components of `TensorCat.InternalHom.operations h` are its evaluations, multiplications and unit
morphisms.

* The evaluation is universal: every morphism `Z ⊙ₗ M₁ ⟶ M₂` factors through it by exactly one
  morphism `Z ⟶ Hom(M₁, M₂)`, the one matched with it by the representing bijection.
* The multiplication, followed by the evaluation, evaluates twice, and the unit morphism,
  followed by the evaluation, is the unit constraint of the action; each is the only morphism
  with this property.
* Laws: the multiplication is associative for four objects and the unit morphisms are left and
  right units for it, so that `Hom(X, X)` is an algebra in `C`, the algebra of internal
  endomorphisms (`TensorCat.InternalEnd`), which acts on `Hom(X, Y)` from the right, as
  `Hom(Y, Y)` does from the left.
* The family chosen does not matter: between two families there are isomorphisms of the
  representing objects carrying evaluation to evaluation, multiplication to multiplication and
  unit to unit.
* Values.  Types acting on themselves: the evaluation applies a function to an argument, the
  multiplication is the composition of functions with the first factor applied last, and the
  unit morphism picks the identity function; the projection is not the evaluation, the
  composition in the other order is not the multiplication and a constant function is not the
  unit.  A rigid monoidal category acting on itself: the internal Hom is `Y ⊗ Xᘁ`, the
  evaluation and the multiplication contract by the evaluation of the dual pair, and the unit
  morphism is the coevaluation; finite-dimensional vector spaces are a case.
* The adjoint form: where `Z ↦ Z ⊙ₗ m` has a right adjoint for every `m`
  (`MonoidalLeftAction.HasInternalHom`), the values of the adjoints are a family of internal
  Homs, and its operations are `MonoidalLeftAction.internalHomEv`,
  `MonoidalLeftAction.internalHomMul` and `MonoidalLeftAction.internalHomOne`.
-/

namespace TensorCat.InternalHomOperationsSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂ u

/-! ### Types acting on themselves: application and composition of functions -/

section Types

/-- Example.  In the category of types acting on itself by products, the functions from `X` to
`Y` are an internal Hom from `X` to `Y`: the representing bijection is currying. -/
def typeHom (X Y : Type u) : InternalHom (Type u) X Y where
  obj := X → Y
  homEquiv Z :=
    { toFun := fun g => ↾fun z x => g (z, x)
      invFun := fun f => ↾fun p : Z × X => f p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  homEquiv_naturality := fun _ _ => rfl

/-- Value.  The evaluation of function types applies a function to an argument. -/
theorem operations_typeHom_ev (X Y : Type u) (f : X → Y) (x : X) :
    (InternalHom.operations typeHom.{u}).1 X Y (f, x) = f x := rfl

/-- Value.  The multiplication of function types is the composition of functions: the first
factor, out of `Y`, is applied last. -/
theorem operations_typeHom_mul (X Y Z : Type u) (g : Y → Z) (f : X → Y) :
    (InternalHom.operations typeHom.{u}).2.1 X Y Z (g, f) = g ∘ f := rfl

/-- Value.  The unit morphism of the functions from `X` to `X` picks the identity function. -/
theorem operations_typeHom_unit (X : Type u) (x : PUnit) :
    (InternalHom.operations typeHom.{u}).2.2 X x = id := rfl

/-- The order of the factors matters: on the functions from the two-element type to itself the
multiplication is not commutative. -/
theorem exists_operations_typeHom_mul_ne :
    ∃ g f : Bool → Bool,
      (InternalHom.operations typeHom.{0}).2.1 Bool Bool Bool (g, f) ≠
        (InternalHom.operations typeHom.{0}).2.1 Bool Bool Bool (f, g) :=
  ⟨fun _ => true, fun _ => false, fun h => Bool.noConfusion (congrFun h true)⟩

/-- Non-example.  The projection of a pair (function, argument) to its argument is not the
evaluation of the functions from the two-element type to itself. -/
theorem snd_ne_operations_typeHom_ev :
    (↾fun p : (Bool → Bool) × Bool => p.2) ≠ (InternalHom.operations typeHom.{0}).1 Bool Bool :=
  fun h => Bool.noConfusion
    (types_congr_hom h ((fun _ => true, false) : (Bool → Bool) × Bool))

/-- Non-example.  The composition of functions in the other order, the first factor applied
first, is not the multiplication of the functions from the two-element type to itself. -/
theorem comp_swap_ne_operations_typeHom_mul :
    (↾fun p : (Bool → Bool) × (Bool → Bool) => p.2 ∘ p.1) ≠
      (InternalHom.operations typeHom.{0}).2.1 Bool Bool Bool :=
  fun h => Bool.noConfusion
    (congrFun (types_congr_hom h ((fun _ => true, fun _ => false) :
      (Bool → Bool) × (Bool → Bool))) true)

/-- Non-example.  The morphism picking a constant function is not the unit morphism of the
functions from the two-element type to itself. -/
theorem const_ne_operations_typeHom_unit :
    (↾fun _ : PUnit => fun _ : Bool => true) ≠ (InternalHom.operations typeHom.{0}).2.2 Bool :=
  fun h => Bool.noConfusion (congrFun (types_congr_hom h PUnit.unit) false)

end Types

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] (h : ∀ M₁ M₂ : M, InternalHom C M₁ M₂)

/-! ### The evaluation -/

/-- The evaluation is universal: every morphism `g : Z ⊙ₗ M₁ ⟶ M₂` is, for exactly one morphism
`f : Z ⟶ Hom(M₁, M₂)`, the morphism `f` acting on `M₁` followed by the evaluation. -/
theorem existsUnique_actionHomLeft_comp_ev {M₁ M₂ : M} {Z : C} (g : Z ⊙ₗ M₁ ⟶ M₂) :
    ∃! f : Z ⟶ (h M₁ M₂).obj, f ⊵ₗ M₁ ≫ (InternalHom.operations h).1 M₁ M₂ = g :=
  ⟨(h M₁ M₂).homEquiv Z g, InternalHom.homEquiv_actionHomLeft_comp_ev (h M₁ M₂) g, fun _ hf =>
    InternalHom.hom_ext_ev (h M₁ M₂)
      (hf.trans (InternalHom.homEquiv_actionHomLeft_comp_ev (h M₁ M₂) g).symm)⟩

/-- The representing bijection is recovered from the evaluation: the morphism `Z ⊙ₗ M₁ ⟶ M₂`
matched with `f : Z ⟶ Hom(M₁, M₂)` is `f` acting on `M₁`, followed by the evaluation. -/
theorem homEquiv_symm_eq_actionHomLeft_comp_ev {M₁ M₂ : M} {Z : C} (f : Z ⟶ (h M₁ M₂).obj) :
    ((h M₁ M₂).homEquiv Z).symm f = f ⊵ₗ M₁ ≫ (InternalHom.operations h).1 M₁ M₂ :=
  InternalHom.homEquiv_symm_apply (h M₁ M₂) f

/-! ### The multiplication and the unit, through the evaluation -/

/-- Evaluating a product: the multiplication acting on `M₁`, followed by the evaluation of
`Hom(M₁, M₃)`, is the evaluation of `Hom(M₁, M₂)` followed by the evaluation of `Hom(M₂, M₃)`,
after the associativity constraint of the action. -/
theorem mul_actionHomLeft_comp_ev (M₁ M₂ M₃ : M) :
    (InternalHom.operations h).2.1 M₁ M₂ M₃ ⊵ₗ M₁ ≫ (InternalHom.operations h).1 M₁ M₃ =
      (αₗ (h M₂ M₃).obj (h M₁ M₂).obj M₁).hom ≫
        (h M₂ M₃).obj ⊴ₗ (InternalHom.operations h).1 M₁ M₂ ≫
          (InternalHom.operations h).1 M₂ M₃ :=
  InternalHom.comp_ev (h M₁ M₂) (h M₂ M₃) (h M₁ M₃)

/-- The multiplication is the only morphism `Hom(M₂, M₃) ⊗ Hom(M₁, M₂) ⟶ Hom(M₁, M₃)` that
evaluates on `M₁` as the two evaluations one after the other. -/
theorem eq_mul_of_ev (M₁ M₂ M₃ : M) (m : (h M₂ M₃).obj ⊗ (h M₁ M₂).obj ⟶ (h M₁ M₃).obj)
    (w : m ⊵ₗ M₁ ≫ (InternalHom.operations h).1 M₁ M₃ =
      (αₗ (h M₂ M₃).obj (h M₁ M₂).obj M₁).hom ≫
        (h M₂ M₃).obj ⊴ₗ (InternalHom.operations h).1 M₁ M₂ ≫
          (InternalHom.operations h).1 M₂ M₃) :
    m = (InternalHom.operations h).2.1 M₁ M₂ M₃ :=
  InternalHom.hom_ext_ev (h M₁ M₃) (w.trans (mul_actionHomLeft_comp_ev h M₁ M₂ M₃).symm)

/-- The unit morphism acting on `X`, followed by the evaluation, is the unit constraint of the
action: through the evaluation the unit morphism acts on `X` as the identity. -/
theorem unit_actionHomLeft_comp_ev (X : M) :
    (InternalHom.operations h).2.2 X ⊵ₗ X ≫ (InternalHom.operations h).1 X X = (λₗ X).hom :=
  InternalHom.unit_ev (h X X)

/-- The unit morphism is the only morphism `𝟙_ C ⟶ Hom(X, X)` that acts on `X` through the
evaluation as the unit constraint. -/
theorem eq_unit_of_ev (X : M) (e : 𝟙_ C ⟶ (h X X).obj)
    (w : e ⊵ₗ X ≫ (InternalHom.operations h).1 X X = (λₗ X).hom) :
    e = (InternalHom.operations h).2.2 X :=
  InternalHom.hom_ext_ev (h X X) (w.trans (unit_actionHomLeft_comp_ev h X).symm)

/-! ### Associativity and units -/

/-- The multiplication of internal Homs is associative: for four objects the two ways of
multiplying `Hom(M₃, M₄) ⊗ Hom(M₂, M₃) ⊗ Hom(M₁, M₂)` into `Hom(M₁, M₄)` agree. -/
theorem mul_assoc (M₁ M₂ M₃ M₄ : M) :
    (InternalHom.operations h).2.1 M₂ M₃ M₄ ▷ (h M₁ M₂).obj ≫
        (InternalHom.operations h).2.1 M₁ M₂ M₄ =
      (α_ (h M₃ M₄).obj (h M₂ M₃).obj (h M₁ M₂).obj).hom ≫
        (h M₃ M₄).obj ◁ (InternalHom.operations h).2.1 M₁ M₂ M₃ ≫
          (InternalHom.operations h).2.1 M₁ M₃ M₄ :=
  InternalHom.comp_assoc (h M₁ M₂) (h M₂ M₃) (h M₃ M₄) (h M₁ M₃) (h M₂ M₄) (h M₁ M₄)

/-- The unit morphism of `Hom(Y, Y)` is a left unit for the multiplication. -/
theorem unit_mul (X Y : M) :
    (InternalHom.operations h).2.2 Y ▷ (h X Y).obj ≫ (InternalHom.operations h).2.1 X Y Y =
      (λ_ (h X Y).obj).hom :=
  InternalHom.unit_comp (h X Y) (h Y Y)

/-- The unit morphism of `Hom(X, X)` is a right unit for the multiplication. -/
theorem mul_unit (X Y : M) :
    (h X Y).obj ◁ (InternalHom.operations h).2.2 X ≫ (InternalHom.operations h).2.1 X X Y =
      (ρ_ (h X Y).obj).hom :=
  InternalHom.comp_unit (h X X) (h X Y)

/-! ### The algebra of internal endomorphisms -/

/-- Every internal Hom `Hom(X, X)` of the family is an algebra in `C` under the multiplication
and the unit morphism: with these it is an algebra of internal endomorphisms of `X`. -/
def internalEnd (X : M) : InternalEnd C X where
  toInternalHom := h X X
  monObj :=
    { one := (InternalHom.operations h).2.2 X
      mul := (InternalHom.operations h).2.1 X X X
      one_mul := unit_mul h X X
      mul_one := mul_unit h X X
      mul_assoc := mul_assoc h X X X X }
  mul_one_eq := ⟨rfl, rfl⟩

/-- The algebra of internal endomorphisms built on `Hom(X, X)` has the multiplication of
internal Homs as its multiplication. -/
theorem internalEnd_mul (X : M) :
    (internalEnd h X).monObj.mul = (InternalHom.operations h).2.1 X X X := rfl

/-- The algebra of internal endomorphisms built on `Hom(X, X)` has the unit morphism as its
unit. -/
theorem internalEnd_one (X : M) :
    (internalEnd h X).monObj.one = (InternalHom.operations h).2.2 X := rfl

/-- The internal Hom from `X` to `Y` is acted on from the right by the algebra `Hom(X, X)`:
acting twice is acting by the product. -/
theorem mul_rightAction (X Y : M) :
    (InternalHom.operations h).2.1 X X Y ▷ (h X X).obj ≫ (InternalHom.operations h).2.1 X X Y =
      (α_ (h X Y).obj (h X X).obj (h X X).obj).hom ≫
        (h X Y).obj ◁ (InternalHom.operations h).2.1 X X X ≫
          (InternalHom.operations h).2.1 X X Y :=
  mul_assoc h X X X Y

/-- The internal Hom from `X` to `Y` is acted on from the left by the algebra `Hom(Y, Y)`:
acting twice is acting by the product. -/
theorem mul_leftAction (X Y : M) :
    (InternalHom.operations h).2.1 Y Y Y ▷ (h X Y).obj ≫ (InternalHom.operations h).2.1 X Y Y =
      (α_ (h Y Y).obj (h Y Y).obj (h X Y).obj).hom ≫
        (h Y Y).obj ◁ (InternalHom.operations h).2.1 X Y Y ≫
          (InternalHom.operations h).2.1 X Y Y :=
  mul_assoc h X Y Y Y

/-! ### Independence of the family of internal Homs -/

variable (h' : ∀ M₁ M₂ : M, InternalHom C M₁ M₂)

/-- The multiplication does not depend on the internal Homs chosen: morphisms between internal
Homs that respect the evaluations `InternalHom.ev` carry the morphism `InternalHom.comp` of one
triple to that of the other. -/
theorem comp_comp_eq_of_ev {M₁ M₂ M₃ : M} (h₁₂ h₁₂' : InternalHom C M₁ M₂)
    (h₂₃ h₂₃' : InternalHom C M₂ M₃) (h₁₃ h₁₃' : InternalHom C M₁ M₃)
    (i₁₂ : h₁₂.obj ⟶ h₁₂'.obj) (i₂₃ : h₂₃.obj ⟶ h₂₃'.obj) (i₁₃ : h₁₃.obj ⟶ h₁₃'.obj)
    (w₁₂ : i₁₂ ⊵ₗ M₁ ≫ h₁₂'.ev = h₁₂.ev) (w₂₃ : i₂₃ ⊵ₗ M₂ ≫ h₂₃'.ev = h₂₃.ev)
    (w₁₃ : i₁₃ ⊵ₗ M₁ ≫ h₁₃'.ev = h₁₃.ev) :
    InternalHom.comp h₁₂ h₂₃ h₁₃ ≫ i₁₃ = (i₂₃ ⊗ₘ i₁₂) ≫ InternalHom.comp h₁₂' h₂₃' h₁₃' := by
  apply InternalHom.hom_ext_ev h₁₃'
  rw [comp_actionHomLeft, Category.assoc, w₁₃, InternalHom.comp_ev, comp_actionHomLeft,
    Category.assoc, InternalHom.comp_ev, ← actionHom_id, actionAssocIso_hom_naturality_assoc,
    actionHom_id, actionHom_def, Category.assoc, ← actionHomRight_comp_assoc, w₁₂,
    ← action_exchange_assoc, w₂₃]

/-- The unit morphism does not depend on the internal Hom chosen: a morphism between two
internal Homs from `X` to `X` that respects the evaluations `InternalHom.ev` carries the
morphism `InternalHom.unit` of one to that of the other. -/
theorem unit_comp_eq_of_ev {X : M} (k k' : InternalHom C X X) (i : k.obj ⟶ k'.obj)
    (w : i ⊵ₗ X ≫ k'.ev = k.ev) : k.unit ≫ i = k'.unit := by
  apply InternalHom.hom_ext_ev k'
  rw [comp_actionHomLeft, Category.assoc, w, InternalHom.unit_ev, InternalHom.unit_ev]

/-- The family of internal Homs chosen does not matter: between two families there are
isomorphisms of the representing objects that carry the evaluations, the multiplications and
the unit morphisms of one to those of the other. -/
theorem exists_iso_operations :
    ∃ i : ∀ M₁ M₂ : M, (h M₁ M₂).obj ≅ (h' M₁ M₂).obj,
      (∀ M₁ M₂ : M, (i M₁ M₂).hom ⊵ₗ M₁ ≫ (InternalHom.operations h').1 M₁ M₂ =
        (InternalHom.operations h).1 M₁ M₂) ∧
      (∀ M₁ M₂ M₃ : M, (InternalHom.operations h).2.1 M₁ M₂ M₃ ≫ (i M₁ M₃).hom =
        ((i M₂ M₃).hom ⊗ₘ (i M₁ M₂).hom) ≫ (InternalHom.operations h').2.1 M₁ M₂ M₃) ∧
      ∀ X : M, (InternalHom.operations h).2.2 X ≫ (i X X).hom =
        (InternalHom.operations h').2.2 X := by
  choose i hi using fun M₁ M₂ : M =>
    (InternalHom.existsUnique_iso_ev (h M₁ M₂) (h' M₁ M₂)).exists
  exact ⟨i, hi, fun M₁ M₂ M₃ => comp_comp_eq_of_ev (h M₁ M₂) (h' M₁ M₂) (h M₂ M₃) (h' M₂ M₃)
      (h M₁ M₃) (h' M₁ M₃) _ _ _ (hi M₁ M₂) (hi M₂ M₃) (hi M₁ M₃),
    fun X => unit_comp_eq_of_ev (h X X) (h' X X) _ (hi X X)⟩

/-- Every algebra of internal endomorphisms of `X` is, by an isomorphism of the representing
objects, the object `Hom(X, X)` of the family with its multiplication and its unit morphism. -/
theorem exists_iso_internalEnd (X : M) (A : InternalEnd C X) :
    ∃ i : A.obj ≅ (h X X).obj,
      A.monObj.mul ≫ i.hom = (i.hom ⊗ₘ i.hom) ≫ (InternalHom.operations h).2.1 X X X ∧
        A.monObj.one ≫ i.hom = (InternalHom.operations h).2.2 X := by
  obtain ⟨i, hi, -⟩ := InternalHom.existsUnique_iso_ev A.toInternalHom (h X X)
  refine ⟨i, ?_, ?_⟩
  · rw [A.mul_eq_comp]
    exact comp_comp_eq_of_ev A.toInternalHom (h X X) A.toInternalHom (h X X) A.toInternalHom
      (h X X) i.hom i.hom i.hom hi hi hi
  · rw [A.one_eq_unit]
    exact unit_comp_eq_of_ev A.toInternalHom (h X X) i.hom hi

/-! ### The calculus of internal Homs -/

/-- The evaluations of the family are the evaluations `InternalHom.ev` of its members. -/
theorem operations_fst (M₁ M₂ : M) : (InternalHom.operations h).1 M₁ M₂ = (h M₁ M₂).ev := rfl

/-- The multiplications of the family are the morphisms `InternalHom.comp` of the calculus of
internal Homs. -/
theorem operations_snd_fst (M₁ M₂ M₃ : M) :
    (InternalHom.operations h).2.1 M₁ M₂ M₃ =
      InternalHom.comp (h M₁ M₂) (h M₂ M₃) (h M₁ M₃) := rfl

/-- The unit morphisms of the family are the morphisms `InternalHom.unit` of the calculus of
internal Homs. -/
theorem operations_snd_snd (X : M) : (InternalHom.operations h).2.2 X = (h X X).unit := rfl

end General

/-! ### A rigid monoidal category acting on itself: duals -/

section Dual

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Let a monoidal category act on itself by its tensor product, and let `X` have a dual `X'`,
with evaluation `X' ⊗ X ⟶ 𝟙_ C` and coevaluation `𝟙_ C ⟶ X ⊗ X'`.  Then `Y ⊗ X'` is an internal
Hom from `X` to `Y`: the representing bijection is the adjunction between `- ⊗ X` and
`- ⊗ X'`. -/
def ofExactPairing (X X' Y : C) [ExactPairing X X'] : InternalHom C X Y where
  obj := Y ⊗ X'
  homEquiv Z := tensorRightHomEquiv Z X X' Y
  homEquiv_naturality := fun {Z Z'} f g => by
    apply (tensorRightHomEquiv Z X X' Y).symm.injective
    rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
    rfl

variable [RightRigidCategory C]

/-- Example.  In a monoidal category in which every object `X` has a right dual `Xᘁ`, acting on
itself, the objects `Y ⊗ Xᘁ` are a family of internal Homs. -/
def dualHom (X Y : C) : InternalHom C X Y := ofExactPairing X Xᘁ Y

/-- Value.  The evaluation `(Y ⊗ Xᘁ) ⊗ X ⟶ Y` of the internal Homs `Y ⊗ Xᘁ` contracts `Xᘁ` with
`X` by the evaluation of the dual pair. -/
theorem operations_dualHom_ev (X Y : C) :
    (InternalHom.operations (dualHom (C := C))).1 X Y =
      (α_ Y Xᘁ X).hom ≫ Y ◁ ε_ X Xᘁ ≫ (ρ_ Y).hom := by
  show 𝟙 (Y ⊗ Xᘁ) ▷ X ≫ (α_ Y Xᘁ X).hom ≫ Y ◁ ε_ X Xᘁ ≫ (ρ_ Y).hom = _
  rw [id_whiskerRight, Category.id_comp]

/-- Value.  The unit morphism `𝟙_ C ⟶ X ⊗ Xᘁ` of the internal Homs `Y ⊗ Xᘁ` is the coevaluation
of the dual pair. -/
theorem operations_dualHom_unit (X : C) :
    (InternalHom.operations (dualHom (C := C))).2.2 X = η_ X Xᘁ := by
  show (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ X Xᘁ ≫ (α_ (𝟙_ C) X Xᘁ).inv ≫ (λ_ X).hom ▷ Xᘁ = η_ X Xᘁ
  simp [unitors_equal]

/-- Value.  The multiplication `(Z ⊗ Yᘁ) ⊗ (Y ⊗ Xᘁ) ⟶ Z ⊗ Xᘁ` of the internal Homs `Y ⊗ Xᘁ`
contracts the two middle factors `Yᘁ` and `Y` by the evaluation of the dual pair. -/
theorem operations_dualHom_mul (X Y Z : C) :
    (InternalHom.operations (dualHom (C := C))).2.1 X Y Z =
      (α_ Z Yᘁ (Y ⊗ Xᘁ)).hom ≫ Z ◁ ((α_ Yᘁ Y Xᘁ).inv ≫ ε_ Y Yᘁ ▷ Xᘁ ≫ (λ_ Xᘁ).hom) := by
  apply InternalHom.hom_ext_ev (dualHom X Z)
  refine (mul_actionHomLeft_comp_ev dualHom X Y Z).trans ?_
  change _ = _ ⊵ₗ X ≫ (InternalHom.operations (dualHom (C := C))).1 X Z
  simp only [operations_dualHom_ev]
  show (α_ (Z ⊗ Yᘁ) (Y ⊗ Xᘁ) X).hom ≫ (Z ⊗ Yᘁ) ◁ ((α_ Y Xᘁ X).hom ≫ Y ◁ ε_ X Xᘁ ≫ (ρ_ Y).hom) ≫
      (α_ Z Yᘁ Y).hom ≫ Z ◁ ε_ Y Yᘁ ≫ (ρ_ Z).hom =
    ((α_ Z Yᘁ (Y ⊗ Xᘁ)).hom ≫ Z ◁ ((α_ Yᘁ Y Xᘁ).inv ≫ ε_ Y Yᘁ ▷ Xᘁ ≫ (λ_ Xᘁ).hom)) ▷ X ≫
      (α_ Z Xᘁ X).hom ≫ Z ◁ ε_ X Xᘁ ≫ (ρ_ Z).hom
  calc _ = 𝟙 _ ⊗≫ Z ◁ ((Yᘁ ⊗ Y) ◁ ε_ X Xᘁ ≫ ε_ Y Yᘁ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ (ε_ Y Yᘁ ▷ (Xᘁ ⊗ X) ≫ 𝟙_ C ◁ ε_ X Xᘁ) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by monoidal

/-- Example.  In the finite-dimensional rational vector spaces acting on themselves, the internal
Hom from `V` to itself is `V ⊗ V*`, and its unit morphism is the coevaluation of `V`. -/
theorem operations_fgModuleCat_unit (V : FGModuleCat.{0} ℚ) :
    (InternalHom.operations (dualHom (C := FGModuleCat.{0} ℚ))).2.2 V = η_ V Vᘁ :=
  operations_dualHom_unit V

/-- Example.  In the finite-dimensional rational vector spaces, the multiplication
`(W ⊗ V*) ⊗ (V ⊗ U*) ⟶ W ⊗ U*` of internal Homs contracts `V*` with `V`. -/
theorem operations_fgModuleCat_mul (U V W : FGModuleCat.{0} ℚ) :
    (InternalHom.operations (dualHom (C := FGModuleCat.{0} ℚ))).2.1 U V W =
      (α_ W Vᘁ (V ⊗ Uᘁ)).hom ≫ W ◁ ((α_ Vᘁ V Uᘁ).inv ≫ ε_ V Vᘁ ▷ Uᘁ ≫ (λ_ Uᘁ).hom) :=
  operations_dualHom_mul U V W

end Dual

/-! ### The adjoint form of internal Homs -/

section Adjoint

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [HasInternalHom C M]

/-- Example.  When the functor `Z ↦ Z ⊙ₗ m` has a right adjoint for every object `m`
(`MonoidalLeftAction.HasInternalHom`), the values of the right adjoints are a family of internal
Homs: the representing bijection is the bijection of the adjunction. -/
noncomputable def ofHasInternalHom (m n : M) : InternalHom C m n where
  obj := (internalHomFunctor C m).obj n
  homEquiv Z := (internalHomAdjunction C m).homEquiv Z n
  homEquiv_naturality := fun f g => (internalHomAdjunction C m).homEquiv_naturality_left f g

/-- The evaluation of the internal Homs given by the right adjoints is the counit of the
adjunction, `MonoidalLeftAction.internalHomEv`. -/
theorem operations_ofHasInternalHom_ev (m n : M) :
    (InternalHom.operations (ofHasInternalHom (C := C) (M := M))).1 m n = internalHomEv C m n := by
  have h := (internalHomAdjunction C m).homEquiv_counit _ n (𝟙 ((internalHomFunctor C m).obj n))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

/-- The multiplication of the internal Homs given by the right adjoints is the composition
morphism `MonoidalLeftAction.internalHomMul` of the adjoint form. -/
theorem operations_ofHasInternalHom_mul (m₁ m₂ m₃ : M) :
    (InternalHom.operations (ofHasInternalHom (C := C) (M := M))).2.1 m₁ m₂ m₃ =
      internalHomMul C m₁ m₂ m₃ := by
  have e₁₂ := operations_ofHasInternalHom_ev (C := C) m₁ m₂
  have e₂₃ := operations_ofHasInternalHom_ev (C := C) m₂ m₃
  change (ofHasInternalHom m₁ m₃).homEquiv _ (_ ≫ _ ⊴ₗ
    (InternalHom.operations (ofHasInternalHom (C := C) (M := M))).1 m₁ m₂ ≫
      (InternalHom.operations (ofHasInternalHom (C := C) (M := M))).1 m₂ m₃) = _
  rw [e₁₂, e₂₃]
  rfl

/-- The unit morphism of the internal Homs given by the right adjoints is the unit
`MonoidalLeftAction.internalHomOne` of the adjoint form. -/
theorem operations_ofHasInternalHom_unit (m : M) :
    (InternalHom.operations (ofHasInternalHom (C := C) (M := M))).2.2 m = internalHomOne C m :=
  rfl

end Adjoint

end TensorCat.InternalHomOperationsSanity
