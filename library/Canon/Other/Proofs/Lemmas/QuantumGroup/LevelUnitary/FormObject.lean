import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Rigid
import Canon.Other.Proofs.Lemmas.Category.Ribbon
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Twisted hermitian forms on modules in a ribbon category

Let `σ` be a map of a Hopf algebra over `ℂ` that reverses the comultiplication and conjugates the
counit, and let a monoidal class of finite-dimensional modules be a ribbon category. A form object
is a module in the class with a sesquilinear form for which `σ` is the adjoint, whose conjugate
symmetry is twisted by `θ⁻¹` and against which the braidings are unitary. Form objects contain the
unit and are closed under tensor products, the form on `X ⊗ Y` being the product form composed
with the braiding.

## Main definitions

* `Canon.FinDimModule.flipPairing`: the product of two pairings, the factors in opposite order.
* `Canon.FinDimModule.FormObject`: a module with a twisted hermitian form.
-/

open CategoryTheory MonoidalCategory ComplexConjugate
open scoped TensorProduct Coalgebra

noncomputable section

namespace Canon.FinDimModule

universe v

variable {H : Type v} [Ring H] [HopfAlgebra ℂ H]

/-- `σ` reverses the comultiplication and conjugates the counit. -/
structure IsCoalgebraStar (σ : H → H) : Prop where
  comul_apply : ∀ u : H, Coalgebra.comul (R := ℂ) (σ u) =
    ∑ i ∈ (ℛ ℂ u).index, σ ((ℛ ℂ u).right i) ⊗ₜ[ℂ] σ ((ℛ ℂ u).left i)
  counit_apply : ∀ u : H, Coalgebra.counit (R := ℂ) (σ u) = conj (Coalgebra.counit (R := ℂ) u)

section Pairing

variable {V V' W W' U U' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']

/-- The product of two pairings, the factors of the second argument in opposite order. -/
def flipPairing (G : V →ₗ⋆[ℂ] Module.Dual ℂ V') (K : W →ₗ⋆[ℂ] Module.Dual ℂ W') :
    V ⊗[ℂ] W →ₗ⋆[ℂ] Module.Dual ℂ (W' ⊗[ℂ] V') :=
  TensorProduct.lift
    ((((TensorProduct.mk ℂ (Module.Dual ℂ W') (Module.Dual ℂ V')).compr₂
      (TensorProduct.dualDistrib ℂ W' V')).flip.comp G).compl₂ K)

theorem flipPairing_tmul (G : V →ₗ⋆[ℂ] Module.Dual ℂ V') (K : W →ₗ⋆[ℂ] Module.Dual ℂ W')
    (x : V) (y : W) (y' : W') (x' : V') :
    flipPairing G K (x ⊗ₜ y) (y' ⊗ₜ x') = K y y' * G x x' :=
  rfl

/-- A sesquilinear map on a tensor product is determined by its values on products. -/
theorem pairing_ext {F F' : V ⊗[ℂ] W →ₗ⋆[ℂ] Module.Dual ℂ (W' ⊗[ℂ] V')}
    (h : ∀ x y y' x', F (x ⊗ₜ y) (y' ⊗ₜ x') = F' (x ⊗ₜ y) (y' ⊗ₜ x')) : F = F' :=
  TensorProduct.ext' fun x y => TensorProduct.ext' fun y' x' => h x y y' x'

theorem flipPairing_assoc (G : V →ₗ⋆[ℂ] Module.Dual ℂ V') (K : W →ₗ⋆[ℂ] Module.Dual ℂ W')
    (L : U →ₗ⋆[ℂ] Module.Dual ℂ U') (a : (V ⊗[ℂ] W) ⊗[ℂ] U) (c : (U' ⊗[ℂ] W') ⊗[ℂ] V') :
    flipPairing G (flipPairing K L) (TensorProduct.assoc ℂ V W U a) c =
      flipPairing (flipPairing G K) L a (TensorProduct.assoc ℂ U' W' V' c) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul a z =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul x y =>
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [map_add, hc, hd]
      | tmul c x' =>
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add c d hc hd => simp only [TensorProduct.add_tmul, map_add, hc, hd]
        | tmul z' y' => simp [flipPairing_tmul, mul_assoc]

/-- Maps adjoint for two pairings stay adjoint after tensoring with a pairing on the left. -/
theorem flipPairing_lTensor {A A' B B' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup A']
    [Module ℂ A'] [AddCommGroup B] [Module ℂ B] [AddCommGroup B'] [Module ℂ B']
    (L : V →ₗ⋆[ℂ] Module.Dual ℂ V') {F : A →ₗ⋆[ℂ] Module.Dual ℂ A'}
    {F' : B →ₗ⋆[ℂ] Module.Dual ℂ B'} {f : B →ₗ[ℂ] A} {g : A' →ₗ[ℂ] B'}
    (h : ∀ b a', F (f b) a' = F' b (g a')) (a : V ⊗[ℂ] B) (c : A' ⊗[ℂ] V') :
    flipPairing L F (f.lTensor V a) c = flipPairing L F' a (g.rTensor V' c) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul x b =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | tmul a' x' => simp [flipPairing_tmul, h]

/-- Maps adjoint for two pairings stay adjoint after tensoring with a pairing on the right. -/
theorem flipPairing_rTensor {A A' B B' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup A']
    [Module ℂ A'] [AddCommGroup B] [Module ℂ B] [AddCommGroup B'] [Module ℂ B']
    (L : V →ₗ⋆[ℂ] Module.Dual ℂ V') {F : A →ₗ⋆[ℂ] Module.Dual ℂ A'}
    {F' : B →ₗ⋆[ℂ] Module.Dual ℂ B'} {f : B →ₗ[ℂ] A} {g : A' →ₗ[ℂ] B'}
    (h : ∀ b a', F (f b) a' = F' b (g a')) (a : B ⊗[ℂ] V) (c : V' ⊗[ℂ] A') :
    flipPairing F L (f.rTensor V a) c = flipPairing F' L a (g.lTensor V' c) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul b x =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | tmul x' a' => simp [flipPairing_tmul, h]

theorem flipPairing_surjective [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
    {G : V →ₗ⋆[ℂ] Module.Dual ℂ V'} (hG : Function.Surjective G)
    {K : W →ₗ⋆[ℂ] Module.Dual ℂ W'} (hK : Function.Surjective K) :
    Function.Surjective (flipPairing G K) := fun φ => by
  obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv ℂ W' V').surjective φ
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add s t hs ht =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hs, ht
    exact ⟨a + b, by simp [ha, hb]⟩
  | tmul χ ψ =>
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hG ψ, hK χ
    exact ⟨x ⊗ₜ y, TensorProduct.ext' fun _ _ => rfl⟩

end Pairing

/-- A pairing of two modules for which `σ` is the adjoint. -/
def IsInvariantPairing (σ : H → H) (X X' : FinDimModule ℂ H)
    (G : X →ₗ⋆[ℂ] Module.Dual ℂ X') : Prop :=
  ∀ (u : H) (x : X) (x' : X'), G (X.action (σ u) x) x' = G x (X'.action u x')

theorem IsInvariantPairing.flipPairing {σ : H → H} (hσ : IsCoalgebraStar σ)
    {X X' Y Y' : FinDimModule ℂ H} {G : X →ₗ⋆[ℂ] Module.Dual ℂ X'}
    {K : Y →ₗ⋆[ℂ] Module.Dual ℂ Y'} (hG : IsInvariantPairing σ X X' G)
    (hK : IsInvariantPairing σ Y Y' K) :
    IsInvariantPairing σ (X ⊗ Y) (Y' ⊗ X') (flipPairing G K) := by
  intro u a c
  show FinDimModule.flipPairing G K (tensorAction X Y (σ u) a) c =
    FinDimModule.flipPairing G K a (tensorAction Y' X' u c)
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul x y =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | tmul y' x' =>
      have e : tensorAction X Y (σ u) (x ⊗ₜ y) = ∑ i ∈ (ℛ ℂ u).index,
          X.action (σ ((ℛ ℂ u).right i)) x ⊗ₜ[ℂ] Y.action (σ ((ℛ ℂ u).left i)) y := by
        simp [tensorAction, hσ.comul_apply u, Module.endTensorEndAlgHom_apply]
      rw [e, tensorAction_tmul, map_sum, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [flipPairing_tmul, flipPairing_tmul, hG, hK]

variable {P : ObjectProperty (FinDimModule ℂ H)}

/-- The linear map under a morphism of a full subcategory of modules. -/
abbrev lin {X Y : P.FullSubcategory} (f : X ⟶ Y) : X.obj →ₗ[ℂ] Y.obj :=
  f.hom.hom.hom.hom

theorem lin_injective {X Y : P.FullSubcategory} :
    Function.Injective (lin (P := P) (X := X) (Y := Y)) := fun _ _ h =>
  InducedCategory.hom_ext (hom_ext (FGModuleCat.hom_ext h))

theorem lin_comm {X Y : P.FullSubcategory} (f : X ⟶ Y) (u : H) (x : X.obj) :
    lin f (X.obj.action u x) = Y.obj.action u (lin f x) :=
  LinearMap.congr_fun (f.hom.comm u) x

theorem lin_inv_lin_hom {X Y : P.FullSubcategory} (e : X ≅ Y) (x : X.obj) :
    lin e.inv (lin e.hom x) = x :=
  LinearMap.congr_fun (congrArg lin e.hom_inv_id) x

theorem lin_hom_lin_inv {X Y : P.FullSubcategory} (e : X ≅ Y) (y : Y.obj) :
    lin e.hom (lin e.inv y) = y :=
  LinearMap.congr_fun (congrArg lin e.inv_hom_id) y

variable [P.IsMonoidal] [BraidedCategory P.FullSubcategory]

/-- The braiding as a map of the spaces. -/
abbrev braidMap (X Y : P.FullSubcategory) : X.obj ⊗[ℂ] Y.obj →ₗ[ℂ] Y.obj ⊗[ℂ] X.obj :=
  lin (β_ X Y).hom

/-- The inverse braiding as a map of the spaces. -/
abbrev braidInvMap (X Y : P.FullSubcategory) : Y.obj ⊗[ℂ] X.obj →ₗ[ℂ] X.obj ⊗[ℂ] Y.obj :=
  lin (β_ X Y).inv

/-- The form on `X ⊗ Y` of two forms: the product form after the braiding. -/
def tensorForm {X Y : P.FullSubcategory} (G : X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj)
    (K : Y.obj →ₗ⋆[ℂ] Module.Dual ℂ Y.obj) :
    X.obj ⊗[ℂ] Y.obj →ₗ⋆[ℂ] Module.Dual ℂ (X.obj ⊗[ℂ] Y.obj) :=
  (braidMap X Y).dualMap.comp (flipPairing G K)

theorem tensorForm_apply {X Y : P.FullSubcategory} (G : X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj)
    (K : Y.obj →ₗ⋆[ℂ] Module.Dual ℂ Y.obj) (a b : X.obj ⊗[ℂ] Y.obj) :
    tensorForm G K a b = flipPairing G K a (braidMap X Y b) :=
  rfl

/-- The braidings with every invariantly paired module are unitary for `G`. -/
def IsBraidUnitary (σ : H → H) (X : P.FullSubcategory)
    (G : X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj) : Prop :=
  ∀ (Y : P.FullSubcategory) (K : Y.obj →ₗ⋆[ℂ] Module.Dual ℂ Y.obj),
    IsInvariantPairing σ Y.obj Y.obj K →
      ∀ c c' : Y.obj ⊗[ℂ] X.obj,
        flipPairing G K (braidMap Y X c) c' = flipPairing K G c (braidInvMap X Y c')

theorem isInvariantPairing_tensorForm {σ : H → H} (hσ : IsCoalgebraStar σ)
    {X Y : P.FullSubcategory} {G : X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj}
    {K : Y.obj →ₗ⋆[ℂ] Module.Dual ℂ Y.obj} (hG : IsInvariantPairing σ X.obj X.obj G)
    (hK : IsInvariantPairing σ Y.obj Y.obj K) :
    IsInvariantPairing σ (X ⊗ Y).obj (X ⊗ Y).obj (tensorForm G K) := fun u a b =>
  (hG.flipPairing hσ hK u a _).trans
    (congrArg (FinDimModule.flipPairing G K a) (lin_comm (β_ X Y).hom u b).symm)

variable [RightRigidCategory P.FullSubcategory] [RibbonCategory P.FullSubcategory]

variable (P) in
/-- A module of the class with a non-degenerate invariant sesquilinear form which is hermitian up
to the inverse twist and against which the braidings are unitary. -/
structure FormObject (σ : H → H) where
  /-- The module. -/
  obj : P.FullSubcategory
  /-- The form, conjugate linear in the first argument. -/
  form : obj.obj →ₗ⋆[ℂ] Module.Dual ℂ obj.obj
  invariant : IsInvariantPairing σ obj.obj obj.obj form
  surjective : Function.Surjective form
  conj_form : ∀ x y : obj.obj,
    conj (form y x) = form x (lin (RibbonCategory.twist obj).inv y)
  unitary : IsBraidUnitary σ obj form

namespace FormObject

variable {σ : H → H}

theorem injective (A : FormObject P σ) : Function.Injective A.form :=
  (injective_iff_map_eq_zero A.form).2 fun z hz => by
    have h : lin (RibbonCategory.twist A.obj).inv z = 0 :=
      (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
        obtain ⟨x, rfl⟩ := A.surjective φ
        rw [← A.conj_form, hz]
        simp
    simpa [lin_hom_lin_inv] using congrArg (lin (RibbonCategory.twist A.obj).hom) h

theorem form_ext (A : FormObject P σ) {a b : A.obj.obj} (h : ∀ y, A.form a y = A.form b y) :
    a = b :=
  A.injective (LinearMap.ext h)

/-- The form `c, d ↦ conj c * d` on the line. -/
def unitForm : ℂ →ₗ⋆[ℂ] Module.Dual ℂ ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun c d : ℂ => conj c * d)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) fun _ _ _ => by simp [mul_left_comm]

theorem unitForm_apply (c d : ℂ) : unitForm c d = conj c * d :=
  rfl

omit [BraidedCategory P.FullSubcategory] [RightRigidCategory P.FullSubcategory]
  [RibbonCategory P.FullSubcategory] in
/-- The right unitor followed by the inverse of the left one exchanges the factors. -/
theorem lin_rightUnitor_leftUnitor_inv (Y : P.FullSubcategory) (y : Y.obj) (r : ℂ) :
    lin ((ρ_ Y).hom ≫ (λ_ Y).inv) (y ⊗ₜ[ℂ] r) = r ⊗ₜ[ℂ] y := by
  show (1 : ℂ) ⊗ₜ[ℂ] (r • y) = r ⊗ₜ[ℂ] y
  rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]

variable (P σ) in
/-- The unit with its standard form. -/
def unit (hσ : IsCoalgebraStar σ) : FormObject P σ where
  obj := 𝟙_ P.FullSubcategory
  form := unitForm
  invariant := fun u (c : ℂ) (d : ℂ) => by
    show conj (Coalgebra.counit (R := ℂ) (σ u) * c) * d =
      conj c * (Coalgebra.counit (R := ℂ) u * d)
    rw [hσ.counit_apply, map_mul, Complex.conj_conj]
    ring
  surjective := fun (φ : Module.Dual ℂ ℂ) =>
    ⟨(conj (φ 1) : ℂ), LinearMap.ext fun (d : ℂ) => show conj (conj (φ 1)) * d = φ d by
      rw [Complex.conj_conj, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]⟩
  conj_form := fun (c : ℂ) (d : ℂ) => by
    have e : RibbonCategory.twist (𝟙_ P.FullSubcategory) = Iso.refl _ :=
      RibbonCategory.twist_tensorUnit
    rw [e]
    show conj (conj d * c) = conj c * d
    rw [map_mul, Complex.conj_conj, mul_comm]
  unitary Y K _ := by
    have e₁ : lin (β_ Y (𝟙_ P.FullSubcategory)).hom = lin ((ρ_ Y).hom ≫ (λ_ Y).inv) := by
      rw [braiding_tensorUnit_right]
    have e₂ : lin (β_ (𝟙_ P.FullSubcategory) Y).inv = lin ((ρ_ Y).hom ≫ (λ_ Y).inv) := by
      rw [show (β_ (𝟙_ P.FullSubcategory) Y).inv = (ρ_ Y).hom ≫ (λ_ Y).inv from
        (cancel_epi (β_ (𝟙_ P.FullSubcategory) Y).hom).1 (by simp)]
    intro c c'
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul y r =>
      induction c' using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul y' s =>
        show flipPairing unitForm K (lin (β_ Y (𝟙_ P.FullSubcategory)).hom (y ⊗ₜ[ℂ] r))
            (y' ⊗ₜ[ℂ] s) =
          flipPairing K unitForm (y ⊗ₜ[ℂ] r)
            (lin (β_ (𝟙_ P.FullSubcategory) Y).inv (y' ⊗ₜ[ℂ] s))
        erw [e₁, e₂, lin_rightUnitor_leftUnitor_inv, lin_rightUnitor_leftUnitor_inv,
          flipPairing_tmul, flipPairing_tmul]
        exact mul_comm _ _

/-- The product of the forms, conjugated, is the product in the other order after the inverse
twists. -/
theorem conj_flipPairing (A B : FormObject P σ) (a : A.obj.obj ⊗[ℂ] B.obj.obj)
    (c : B.obj.obj ⊗[ℂ] A.obj.obj) :
    conj (flipPairing A.form B.form a c) = flipPairing B.form A.form c
      (TensorProduct.map (lin (RibbonCategory.twist A.obj).inv)
        (lin (RibbonCategory.twist B.obj).inv) a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul x y =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, LinearMap.add_apply, hc, hd]
    | tmul y' x' =>
      rw [TensorProduct.map_tmul, flipPairing_tmul, flipPairing_tmul, map_mul, A.conj_form,
        B.conj_form, mul_comm]

omit [RightRigidCategory P.FullSubcategory] [RibbonCategory P.FullSubcategory] in
theorem braidMap_injective (X Y : P.FullSubcategory) : Function.Injective (braidMap X Y) :=
  fun a b h =>
    (lin_inv_lin_hom (β_ X Y) a).symm.trans
      ((congrArg (lin (β_ X Y).inv) h).trans (lin_inv_lin_hom (β_ X Y) b))

theorem tensorForm_surjective (A B : FormObject P σ) :
    Function.Surjective (tensorForm A.form B.form) :=
  (LinearMap.dualMap_surjective_of_injective (braidMap_injective A.obj B.obj)).comp
    (flipPairing_surjective A.surjective B.surjective)

omit [RightRigidCategory P.FullSubcategory] [RibbonCategory P.FullSubcategory] in
/-- The braiding with a tensor product is unitary when the braidings with both factors are. -/
theorem isBraidUnitary_tensorForm {X Y : P.FullSubcategory}
    {G : X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj} {K : Y.obj →ₗ⋆[ℂ] Module.Dual ℂ Y.obj}
    (hG : IsBraidUnitary σ X G) (hK : IsBraidUnitary σ Y K) :
    IsBraidUnitary σ (X ⊗ Y) (tensorForm G K) := by
  intro Z L hL c c'
  have hf : (β_ Z (X ⊗ Y)).hom =
      (α_ Z X Y).inv ≫ (β_ Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫ X ◁ (β_ Z Y).hom ≫
        (α_ X Y Z).inv :=
    BraidedCategory.braiding_tensor_right_hom Z X Y
  have hr : (β_ (Y ⊗ X) Z).inv =
      (α_ Z Y X).inv ≫ (β_ Y Z).inv ▷ X ≫ (α_ Y Z X).hom ≫ Y ◁ (β_ X Z).inv ≫
        (α_ Y X Z).inv :=
    BraidedCategory.braiding_tensor_left_inv Y X Z
  have hn : (β_ (X ⊗ Y) Z).inv ≫ (β_ X Y).hom ▷ Z =
      Z ◁ (β_ X Y).hom ≫ (β_ (Y ⊗ X) Z).inv := by
    rw [← cancel_epi (β_ (X ⊗ Y) Z).hom, Iso.hom_inv_id_assoc,
      ← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  let d : Z.obj ⊗[ℂ] (Y.obj ⊗[ℂ] X.obj) := (braidMap X Y).lTensor Z.obj c'
  have hslide : ∀ b a', tensorForm G K (LinearMap.id (R := ℂ) b) a' =
      flipPairing G K b (braidMap X Y a') := fun _ _ => rfl
  calc flipPairing (tensorForm G K) L (braidMap Z (X ⊗ Y) c) c'
      = flipPairing (flipPairing G K) L (lin (β_ Z (X ⊗ Y)).hom c) d := by
        have h := flipPairing_rTensor L hslide (lin (β_ Z (X ⊗ Y)).hom c) c'
        rw [LinearMap.rTensor_id] at h
        exact h
    _ = flipPairing L (flipPairing G K) c (lin (β_ (Y ⊗ X) Z).inv d) := by
        let c₀ : (Z.obj ⊗[ℂ] X.obj) ⊗[ℂ] Y.obj := (TensorProduct.assoc ℂ _ _ _).symm c
        let e : (Z.obj ⊗[ℂ] Y.obj) ⊗[ℂ] X.obj := (TensorProduct.assoc ℂ _ _ _).symm d
        let w : (X.obj ⊗[ℂ] Z.obj) ⊗[ℂ] Y.obj := (braidMap Z X).rTensor Y.obj c₀
        let v : X.obj ⊗[ℂ] (Z.obj ⊗[ℂ] Y.obj) := TensorProduct.assoc ℂ _ _ _ w
        let e' : (Y.obj ⊗[ℂ] Z.obj) ⊗[ℂ] X.obj := (braidInvMap Y Z).rTensor X.obj e
        let g : Y.obj ⊗[ℂ] (Z.obj ⊗[ℂ] X.obj) := TensorProduct.assoc ℂ _ _ _ e'
        rw [hf, hr]
        show flipPairing (flipPairing G K) L
            ((TensorProduct.assoc ℂ _ _ _).symm ((braidMap Z Y).lTensor X.obj v)) d =
          flipPairing L (flipPairing G K) c
            ((TensorProduct.assoc ℂ _ _ _).symm ((braidInvMap X Z).lTensor Y.obj g))
        calc _ = flipPairing G (flipPairing K L) ((braidMap Z Y).lTensor X.obj v) e := by
              rw [← LinearEquiv.apply_symm_apply (TensorProduct.assoc ℂ _ _ _) d]
              exact ((flipPairing_assoc G K L _ e).symm.trans
                (by rw [LinearEquiv.apply_symm_apply]))
          _ = flipPairing G (flipPairing L K) v e' := flipPairing_lTensor G (hK Z L hL) v e
          _ = flipPairing (flipPairing G L) K w g := flipPairing_assoc G L K w e'
          _ = flipPairing (flipPairing L G) K c₀ ((braidInvMap X Z).lTensor Y.obj g) :=
              flipPairing_rTensor K (hG Z L hL) c₀ g
          _ = _ := by
              conv_lhs => rw [← LinearEquiv.apply_symm_apply (TensorProduct.assoc ℂ _ _ _)
                ((braidInvMap X Z).lTensor Y.obj g), ← flipPairing_assoc L G K c₀]
              rw [LinearEquiv.apply_symm_apply]
    _ = flipPairing L (flipPairing G K) c
          ((braidMap X Y).rTensor Z.obj (lin (β_ (X ⊗ Y) Z).inv c')) :=
        congrArg _ (LinearMap.congr_fun (congrArg lin hn) c').symm
    _ = flipPairing L (tensorForm G K) c (braidInvMap (X ⊗ Y) Z c') := by
        have h := flipPairing_lTensor L hslide c (lin (β_ (X ⊗ Y) Z).inv c')
        rw [LinearMap.lTensor_id] at h
        exact h.symm

/-- The inverse twist of a product after the braiding is the inverse twists before the inverse
braiding the other way. -/
theorem twist_inv_braiding (X Y : P.FullSubcategory) :
    (RibbonCategory.twist (X ⊗ Y)).inv ≫ (β_ X Y).hom =
      ((RibbonCategory.twist X).inv ⊗ₘ (RibbonCategory.twist Y).inv) ≫ (β_ Y X).inv := by
  rw [← cancel_epi (RibbonCategory.twist (X ⊗ Y)).hom, Iso.hom_inv_id_assoc,
    RibbonCategory.twist_tensor]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- The tensor product of form objects. -/
def tensor (hσ : IsCoalgebraStar σ) (A B : FormObject P σ) : FormObject P σ where
  obj := A.obj ⊗ B.obj
  form := tensorForm A.form B.form
  invariant := isInvariantPairing_tensorForm hσ A.invariant B.invariant
  surjective := tensorForm_surjective A B
  conj_form := fun (a b : A.obj.obj ⊗[ℂ] B.obj.obj) => by
    show conj (flipPairing A.form B.form b (braidMap A.obj B.obj a)) = _
    rw [conj_flipPairing, B.unitary A.obj A.form A.invariant]
    exact congrArg (flipPairing A.form B.form a)
      (LinearMap.congr_fun (congrArg lin (twist_inv_braiding A.obj B.obj)) b).symm
  unitary := isBraidUnitary_tensorForm A.unitary B.unitary

end FormObject

end Canon.FinDimModule

end
