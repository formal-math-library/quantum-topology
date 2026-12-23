import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.TensorProduct.Finite


universe u v w

open Coalgebra TensorProduct WithConv

namespace WeakHopfAlgebra

section Counital
variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]
  [CoalgebraStruct R A]

noncomputable def targetCounitalMap : A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ (counit (R := R) (A := A)).rTensor A ∘ₗ
    LinearMap.mulLeft R (comul (R := R) (1 : A)) ∘ₗ (TensorProduct.mk R A A).flip 1

noncomputable def sourceCounitalMap : A →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ (counit (R := R) (A := A)).lTensor A ∘ₗ
    LinearMap.mulRight R (comul (R := R) (1 : A)) ∘ₗ TensorProduct.mk R A A 1

noncomputable def minimalSubalgebra : Subalgebra R A :=
  Algebra.adjoin R (Set.range (targetCounitalMap R A) ∪ Set.range (sourceCounitalMap R A))

end Counital

end WeakHopfAlgebra

class WeakHopfAlgebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] extends
    Algebra R A, Coalgebra R A where
  comul_mul (a b : A) : comul (a * b) = comul a * comul b
  rTensor_comul_comul_one : comul.rTensor A (comul 1) =
    comul 1 ⊗ₜ[R] (1 : A) * (TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] comul 1)
  rTensor_comul_comul_one' : comul.rTensor A (comul 1) =
    (TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] comul 1) * comul 1 ⊗ₜ[R] (1 : A)
  counit_mul_mul (f g h : A) : counit (f * g * h) = LinearMap.mul' R R
    (TensorProduct.map (counit ∘ₗ LinearMap.mulLeft R f) (counit ∘ₗ LinearMap.mulRight R h)
      (comul g))
  counit_mul_mul' (f g h : A) : counit (f * g * h) = LinearMap.mul' R R
    (TensorProduct.map (counit ∘ₗ LinearMap.mulRight R h) (counit ∘ₗ LinearMap.mulLeft R f)
      (comul g))
  antipode (R) : A →ₗ[R] A
  mul_antipode_lTensor_comul (h : A) :
    LinearMap.mul' R A (antipode.lTensor A (comul h)) = WeakHopfAlgebra.targetCounitalMap R A h
  mul_antipode_rTensor_comul (h : A) :
    LinearMap.mul' R A (antipode.rTensor A (comul h)) = WeakHopfAlgebra.sourceCounitalMap R A h
  antipode_mul_antipode (h : A) : LinearMap.mul' R A (TensorProduct.map
    (LinearMap.mul' R A ∘ₗ antipode.rTensor A) antipode (comul.rTensor A (comul h))) = antipode h

namespace WeakHopfAlgebra

section Arrows
variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]

def harpoonLeft (h : A) (φ : Module.Dual R A) : Module.Dual R A := φ ∘ₗ LinearMap.mulRight R h

def harpoonRight (φ : Module.Dual R A) (h : A) : Module.Dual R A := φ ∘ₗ LinearMap.mulLeft R h

@[inherit_doc] scoped infixr:73 " ⇀ " => harpoonLeft
@[inherit_doc] scoped infixl:73 " ↼ " => harpoonRight

noncomputable def dualHarpoonLeft [CoalgebraStruct R A] (φ : Module.Dual R A) (h : A) : A :=
  TensorProduct.rid R A (φ.lTensor A (comul h))

end Arrows

section Integrals
variable (R : Type u) {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A] [CoalgebraStruct R A]

def IsLeftIntegral (l : A) : Prop := ∀ h : A, h * l = targetCounitalMap R A h * l

def IsRightIntegral (r : A) : Prop := ∀ h : A, r * h = r * sourceCounitalMap R A h

def IsNonDegenerateFunctional (φ : Module.Dual R A) : Prop := Function.Injective fun h : A => h ⇀ φ

def IsNonDegenerateElem (l : A) : Prop :=
  Function.Injective fun ψ : Module.Dual R A => dualHarpoonLeft ψ l

def IsNonDegenerateIntegral (l : A) : Prop :=
  (IsLeftIntegral R l ∨ IsRightIntegral R l) ∧ IsNonDegenerateElem R l

def IsNormalizedIntegral (l : A) : Prop := IsLeftIntegral R l ∧ targetCounitalMap R A l = 1

def IsGroupLike (g : A) : Prop :=
  IsUnit g ∧ comul g = (g ⊗ₜ[R] g) * comul 1 ∧ comul g = comul 1 * (g ⊗ₜ[R] g)

end Integrals

section WHA
variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

def groupLike : Subgroup Aˣ where
  carrier := {u | comul (R := R) (u : A) = ((u : A) ⊗ₜ[R] (u : A)) * comul 1 ∧
    comul (R := R) (u : A) = comul 1 * ((u : A) ⊗ₜ[R] (u : A))}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one, ← Algebra.TensorProduct.one_def, one_mul,
      mul_one, and_self]
  mul_mem' {a b} ha hb := by
    obtain ⟨ha₁, ha₂⟩ := ha
    obtain ⟨hb₁, hb₂⟩ := hb
    refine ⟨?_, ?_⟩ <;> rw [Units.val_mul, comul_mul]
    · conv_lhs => rw [hb₂, ← mul_assoc, ← comul_mul, mul_one, ha₁, mul_assoc, ← hb₂, hb₁,
        ← mul_assoc]
      rw [Algebra.TensorProduct.tmul_mul_tmul]
    · conv_lhs => rw [ha₁, mul_assoc, ← comul_mul, one_mul, hb₂, ← mul_assoc, ← ha₁, ha₂,
        mul_assoc]
      rw [Algebra.TensorProduct.tmul_mul_tmul]
  inv_mem' {a} ha := by
    obtain ⟨h₁, h₂⟩ := ha
    refine ⟨Eq.symm ?_, Eq.symm ?_⟩
    · calc (((a⁻¹ : Aˣ) : A) ⊗ₜ[R] ((a⁻¹ : Aˣ) : A)) * comul 1
          = (((a⁻¹ : Aˣ) : A) ⊗ₜ[R] ((a⁻¹ : Aˣ) : A)) *
              (comul (a : A) * comul ((a⁻¹ : Aˣ) : A)) := by
            rw [← comul_mul, Units.mul_inv]
        _ = comul ((a⁻¹ : Aˣ) : A) := by
            rw [h₁, ← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul,
              ← Algebra.TensorProduct.one_def, one_mul, ← comul_mul, one_mul]
    · calc comul 1 * (((a⁻¹ : Aˣ) : A) ⊗ₜ[R] ((a⁻¹ : Aˣ) : A))
          = comul ((a⁻¹ : Aˣ) : A) * comul (a : A) *
              (((a⁻¹ : Aˣ) : A) ⊗ₜ[R] ((a⁻¹ : Aˣ) : A)) := by
            rw [← comul_mul, Units.inv_mul]
        _ = comul ((a⁻¹ : Aˣ) : A) := by
            rw [h₂, mul_assoc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv,
              ← Algebra.TensorProduct.one_def, mul_one, ← comul_mul, mul_one]

noncomputable def trivialGroupLike : Subgroup Aˣ :=
  groupLike R A ⊓ (minimalSubalgebra R A).toSubmonoid.units

abbrev ReducedGroupLike := ↥(groupLike R A) ⧸ (trivialGroupLike R A).subgroupOf (groupLike R A)

def IsUnimodular : Prop :=
  ∃ l : A, IsLeftIntegral R l ∧ IsRightIntegral R l ∧ IsNonDegenerateElem R l

def dualAntipode : WithConv (Module.Dual R A) →ₗ[R] WithConv (Module.Dual R A) :=
  (WithConv.linearEquiv R _).symm.toLinearMap ∘ₗ (antipode R (A := A)).dualMap ∘ₗ
    (WithConv.linearEquiv R _).toLinearMap

structure _root_.WeakHopfAlgHom (B : Type w) [Semiring B] [WeakHopfAlgebra R B]
    extends A →ₐc[R] B where
  map_antipode (a : A) : toFun (antipode R a) = antipode R (toFun a)

end WHA

section Dual
variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]
  [Module.Free R A] [Module.Finite R A]

@[instance_reducible]
noncomputable def dualCoalgebraStruct : CoalgebraStruct R (WithConv (Module.Dual R A)) where
  comul :=
    (TensorProduct.congr (WithConv.linearEquiv R _) (WithConv.linearEquiv R _)).symm.toLinearMap
      ∘ₗ (TensorProduct.dualDistribEquiv R A A).symm.toLinearMap ∘ₗ (LinearMap.mul' R A).dualMap
      ∘ₗ (WithConv.linearEquiv R _).toLinearMap
  counit := Module.Dual.eval R A 1 ∘ₗ (WithConv.linearEquiv R _).toLinearMap

end Dual

section DualModule
variable {R : Type u} {A : Type v} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [Module.Free R A] [Module.Finite R A]

noncomputable instance instFreeDual : Module.Free R (WithConv (Module.Dual R A)) :=
  Module.Free.of_equiv (WithConv.linearEquiv R (Module.Dual R A)).symm

instance instFiniteDual : Module.Finite R (WithConv (Module.Dual R A)) :=
  Module.Finite.equiv (WithConv.linearEquiv R (Module.Dual R A)).symm

end DualModule

section DualInstance
variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]
  [Module.Free R A] [Module.Finite R A]

local notation "D" => WithConv (Module.Dual R A)
local notation "E" => LinearEquiv.toLinearMap (WithConv.linearEquiv R (Module.Dual R A))
local notation "P2" x => dualDistrib R A A (TensorProduct.map E E x)
local notation "P3" X =>
  dualDistrib R (A ⊗[R] A) A (TensorProduct.map (dualDistrib R A A ∘ₗ TensorProduct.map E E) E X)

attribute [local instance] dualCoalgebraStruct

noncomputable local instance dualTensorSemiring : Semiring (D ⊗[R] D) :=
  Algebra.TensorProduct.instSemiring

noncomputable local instance dualTensorAlgebra : Algebra R (D ⊗[R] D) :=
  Algebra.TensorProduct.instAlgebra

noncomputable local instance dualTensorSemiring₃ : Semiring ((D ⊗[R] D) ⊗[R] D) :=
  @Algebra.TensorProduct.instSemiring R (D ⊗[R] D) D _ dualTensorSemiring dualTensorAlgebra _ _


private theorem p2_inj : Function.Injective (fun x : D ⊗[R] D => dualDistrib R A A
    (TensorProduct.map E E x)) :=
  (TensorProduct.congr (WithConv.linearEquiv R (Module.Dual R A))
    (WithConv.linearEquiv R (Module.Dual R A)) ≪≫ₗ dualDistribEquiv R A A).injective

private theorem p3_inj : Function.Injective (fun X : (D ⊗[R] D) ⊗[R] D =>
    dualDistrib R (A ⊗[R] A) A
      (TensorProduct.map (dualDistrib R A A ∘ₗ TensorProduct.map E E) E X)) :=
  (TensorProduct.congr (TensorProduct.congr (WithConv.linearEquiv R (Module.Dual R A))
    (WithConv.linearEquiv R (Module.Dual R A)) ≪≫ₗ dualDistribEquiv R A A)
    (WithConv.linearEquiv R (Module.Dual R A)) ≪≫ₗ dualDistribEquiv R (A ⊗[R] A) A).injective



private theorem p2_comul' (φ : D) :
    dualDistrib R A A (TensorProduct.map E E (comul (R := R) φ)) = φ.ofConv ∘ₗ LinearMap.mul' R A
        := by
  change dualDistribEquiv R A A (TensorProduct.congr (WithConv.linearEquiv R _)
    (WithConv.linearEquiv R _) ((TensorProduct.congr (WithConv.linearEquiv R _)
    (WithConv.linearEquiv R _)).symm ((dualDistribEquiv R A A).symm
    ((LinearMap.mul' R A).dualMap φ.ofConv)))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

private theorem p2_comul (φ : D) (a b : A) :
    dualDistrib R A A (TensorProduct.map E E (comul (R := R) φ)) (a ⊗ₜ b) = φ.ofConv (a * b) := by
  rw [p2_comul']; rfl


private theorem h_counit (φ : D) : counit (R := R) φ = φ.ofConv 1 := rfl

private theorem h_S (φ : D) (b : A) : (dualAntipode R A φ).ofConv b = φ.ofConv (antipode R b) := rfl

private theorem h_one (b : A) : (1 : D).ofConv b = counit (R := R) b := rfl


private theorem p2_mul (x y : D ⊗[R] D) (a b : A) :
    dualDistrib R A A (TensorProduct.map E E (x * y)) (a ⊗ₜ b) =
      LinearMap.mul' R R (TensorProduct.map (dualDistrib R A A (TensorProduct.map E E x))
          (dualDistrib R A A (TensorProduct.map E E y))
        (tensorTensorTensorComm R A A A A (comul a ⊗ₜ comul b))) := by
  induction x with
  | zero => simp only [zero_mul, map_zero, LinearMap.zero_apply, map_zero_left]
  | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.add_apply, hx, hx', map_add_left]
  | tmul φ ψ =>
    induction y with
    | zero => simp only [mul_zero, map_zero, LinearMap.zero_apply, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, linearEquiv_apply, map_zero_right]
    | add y y' hy hy' => simp only [mul_add, map_add, LinearMap.add_apply, hy,
        TensorProduct.map_tmul, LinearEquiv.coe_coe, linearEquiv_apply, hy', map_add_right]
    | tmul φ' ψ' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, linearEquiv_apply, dualDistrib_apply,
        LinearMap.convMul_apply]
      induction comul (R := R) a with
      | zero => simp only [map_zero, zero_mul, zero_tmul]
      | add s s' hs hs' => simp only [add_tmul, map_add, add_mul, mul_add, hs, hs']
      | tmul a₁ a₂ =>
        induction comul (R := R) b with
        | zero => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, map_zero, mul_zero,
            tmul_zero]
        | add s s' hs hs' => simp only [tmul_add, map_add, mul_add, hs, hs']
        | tmul b₁ b₂ => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
            tensorTensorTensorComm_tmul, dualDistrib_apply]; ring


private theorem p3_tmul (y : D ⊗[R] D) (ψ : D) (u : A ⊗[R] A) (c : A) :
    (P3 (y ⊗ₜ ψ)) (u ⊗ₜ c) = (P2 y) u * ψ.ofConv c := rfl


private theorem p3_mul (X Y : (D ⊗[R] D) ⊗[R] D) (a b c : A) :
    (P3 (X * Y)) ((a ⊗ₜ b) ⊗ₜ c) =
      LinearMap.mul' R R (TensorProduct.map (P3 X) (P3 Y) (tensorTensorTensorComm R (A ⊗[R] A) (A
          ⊗[R] A) A A
        (tensorTensorTensorComm R A A A A (comul a ⊗ₜ comul b) ⊗ₜ comul c))) := by
  induction X with
  | zero => simp only [zero_mul, map_zero, LinearMap.zero_apply, map_zero_left]
  | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.add_apply, hx, hx', map_add_left]
  | tmul x φ =>
    induction Y with
    | zero => simp only [mul_zero, map_zero, LinearMap.zero_apply, TensorProduct.map_tmul,
        LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, linearEquiv_apply,
        map_zero_right]
    | add y y' hy hy' => simp only [mul_add, map_add, LinearMap.add_apply, hy,
        TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        linearEquiv_apply, hy', map_add_right]
    | tmul y ψ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, p3_tmul, p2_mul]
      simp only [LinearMap.convMul_apply]
      induction tensorTensorTensorComm R A A A A (comul a ⊗ₜ comul b) with
      | zero => simp only [map_zero, zero_mul, TensorProduct.map_tmul, LinearMap.coe_comp,
          Function.comp_apply, LinearEquiv.coe_coe, linearEquiv_apply, zero_tmul]
      | add s s' hs hs' => simp only [add_tmul, map_add, add_mul, mul_add, hs, hs']
      | tmul u v =>
        induction comul (R := R) c with
        | zero => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, map_zero, mul_zero,
            LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, linearEquiv_apply,
            tmul_zero]
        | add s s' hs hs' => simp only [tmul_add, map_add, mul_add, hs, hs']
        | tmul c₁ c₂ => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
            LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, linearEquiv_apply,
            tensorTensorTensorComm_tmul, dualDistrib_apply]; ring

private theorem h_rT (x : D ⊗[R] D) (a b c : A) :
    (P3 (LinearMap.rTensor D (comul (R := R) (A := D)) x)) ((a ⊗ₜ b) ⊗ₜ c) =
      (P2 x) ((a * b) ⊗ₜ c) := by
  induction x with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul φ ψ => rw [LinearMap.rTensor_tmul, p3_tmul, p2_comul]; rfl

private theorem h_rT' (x : D ⊗[R] D) :
    (P3 (LinearMap.rTensor D (comul (R := R) (A := D)) x)) =
      (P2 x) ∘ₗ LinearMap.rTensor A (LinearMap.mul' R A) :=
  TensorProduct.ext_threefold fun a b c => by rw [h_rT]; rfl

private theorem h_aS (φ : D) (y : D ⊗[R] D) (a b c : A) :
    (P3 ((TensorProduct.assoc R D D D).symm (φ ⊗ₜ y))) ((a ⊗ₜ b) ⊗ₜ c) =
      φ.ofConv a * (P2 y) (b ⊗ₜ c) := by
  induction y with
  | zero => simp only [tmul_zero, map_zero, LinearMap.zero_apply, mul_zero]
  | add x y hx hy => simp only [tmul_add, map_add, LinearMap.add_apply, hx, hy, mul_add]
  | tmul ψ χ => rw [TensorProduct.assoc_symm_tmul, p3_tmul]; simp only [TensorProduct.map_tmul,
      LinearEquiv.coe_coe, linearEquiv_apply, dualDistrib_apply, mul_assoc]

private theorem h_lT (x : D ⊗[R] D) (a b c : A) :
    (P3 ((TensorProduct.assoc R D D D).symm (LinearMap.lTensor D (comul (R := R) (A := D)) x)))
      ((a ⊗ₜ b) ⊗ₜ c) = (P2 x) (a ⊗ₜ (b * c)) := by
  induction x with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul φ ψ => rw [LinearMap.lTensor_tmul, h_aS, p2_comul]; rfl

private theorem h_lid (x : D ⊗[R] D) (b : A) :
    (TensorProduct.lid R D (LinearMap.rTensor D (counit (R := R) (A := D)) x)).ofConv b =
      (P2 x) (1 ⊗ₜ b) := by
  induction x with
  | zero => simp only [map_zero, ofConv_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, ofConv_add, hx, hy]
  | tmul φ ψ => simp only [LinearMap.rTensor_tmul, h_counit, TensorProduct.lid_tmul, ofConv_smul,
      LinearMap.smul_apply, smul_eq_mul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      linearEquiv_apply, dualDistrib_apply]

private theorem h_rid (x : D ⊗[R] D) (b : A) :
    (TensorProduct.rid R D (LinearMap.lTensor D (counit (R := R) (A := D)) x)).ofConv b =
      (P2 x) (b ⊗ₜ 1) := by
  induction x with
  | zero => simp only [map_zero, ofConv_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, ofConv_add, hx, hy]
  | tmul φ ψ => simp only [LinearMap.lTensor_tmul, h_counit, TensorProduct.rid_tmul, ofConv_smul,
      LinearMap.smul_apply, smul_eq_mul, mul_comm, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      linearEquiv_apply, dualDistrib_apply]

private theorem f_coassoc : (TensorProduct.assoc R D D D).toLinearMap ∘ₗ
    (comul (R := R) (A := D)).rTensor D ∘ₗ comul = (comul (R := R) (A := D)).lTensor D ∘ₗ comul :=
        by
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← LinearEquiv.eq_symm_apply]
  apply p3_inj
  refine TensorProduct.ext_threefold fun a b c => ?_
  beta_reduce
  rw [h_rT, h_lT, p2_comul, p2_comul, mul_assoc]

private theorem f_rTc : (counit (R := R) (A := D)).rTensor D ∘ₗ comul = TensorProduct.mk R R D 1 :=
    by
  refine LinearMap.ext fun φ => ?_
  apply (TensorProduct.lid R D).injective
  refine WithConv.ext (LinearMap.ext fun b => ?_)
  rw [LinearMap.comp_apply, h_lid, p2_comul]
  simp only [one_mul, mk_apply, TensorProduct.lid_tmul, one_smul]

private theorem f_lTc : (counit (R := R) (A := D)).lTensor D ∘ₗ comul = (TensorProduct.mk R D
    R).flip 1 := by
  refine LinearMap.ext fun φ => ?_
  apply (TensorProduct.rid R D).injective
  refine WithConv.ext (LinearMap.ext fun b => ?_)
  rw [LinearMap.comp_apply, h_rid, p2_comul]
  simp only [mul_one, LinearMap.flip_apply, mk_apply, TensorProduct.rid_tmul, one_smul]

private theorem f_comul_mul (a b : D) : comul (R := R) (a * b) = comul a * comul b := by
  apply p2_inj
  refine TensorProduct.ext' fun u v => ?_
  beta_reduce
  rw [p2_mul, p2_comul, p2_comul', p2_comul', LinearMap.convMul_apply,
    WeakHopfAlgebra.comul_mul]
  induction comul (R := R) u with
  | zero => simp only [zero_mul, map_zero, zero_tmul]
  | add s s' hs hs' => simp only [add_mul, add_tmul, map_add, hs, hs']
  | tmul u₁ u₂ =>
    induction comul (R := R) v with
    | zero => simp only [mul_zero, map_zero, tmul_zero]
    | add s s' hs hs' => simp only [mul_add, tmul_add, map_add, hs, hs']
    | tmul v₁ v₂ => simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, tensorTensorTensorComm_tmul, LinearMap.coe_comp, Function.comp_apply]

private theorem f_rcc : (comul (R := R) (A := D)).rTensor D (comul 1) =
    comul 1 ⊗ₜ[R] (1 : D) * (TensorProduct.assoc R D D D).symm ((1 : D) ⊗ₜ[R] comul 1) := by
  apply p3_inj
  refine TensorProduct.ext_threefold fun a b c => ?_
  beta_reduce
  rw [h_rT, p2_comul, p3_mul, h_one, WeakHopfAlgebra.counit_mul_mul]
  induction comul (R := R) b with
  | zero => simp only [map_zero, TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, linearEquiv_apply, tmul_zero, zero_tmul]
  | add s s' hs hs' => simp only [map_add, tmul_add, add_tmul, hs, hs']
  | tmul b₁ b₂ =>
    have ha : a = TensorProduct.rid R A (counit.lTensor A (comul a)) := by
      simp only [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
    have hc : c = TensorProduct.lid R A (counit.rTensor A (comul c)) := by
      simp only [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    conv_lhs => rw [ha, hc]
    induction comul (R := R) a with
    | zero => simp only [map_zero, zero_mul, rTensor_counit_comul, TensorProduct.lid_tmul,
        one_smul, LinearEquiv.coe_coe, linearEquiv_apply, zero_tmul]
    | add s s' hs hs' => simp only [map_add, add_mul, mul_add, add_tmul, tmul_add, hs, hs']
    | tmul a₁ a₂ =>
      induction comul (R := R) c with
      | zero => simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_mul_assoc,
          map_smul, smul_eq_mul, map_zero, mul_zero, LinearEquiv.coe_coe, linearEquiv_apply,
          tensorTensorTensorComm_tmul, tmul_zero]
      | add s s' hs hs' => simp only [map_add, add_mul, mul_add, add_tmul, tmul_add, hs, hs']
      | tmul c₁ c₂ =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_mul_assoc,
            map_smul, smul_eq_mul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
            Algebra.mul_smul_comm, LinearEquiv.coe_coe, linearEquiv_apply,
            tensorTensorTensorComm_tmul, TensorProduct.map_tmul, dualDistrib_apply, p2_comul,
            LinearMap.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply, h_aS,
            LinearMap.mul'_apply]; ring

private theorem f_rcc' : (comul (R := R) (A := D)).rTensor D (comul 1) =
    (TensorProduct.assoc R D D D).symm ((1 : D) ⊗ₜ[R] comul 1) * comul 1 ⊗ₜ[R] (1 : D) := by
  apply p3_inj
  refine TensorProduct.ext_threefold fun a b c => ?_
  beta_reduce
  rw [h_rT, p2_comul, p3_mul, h_one, WeakHopfAlgebra.counit_mul_mul']
  induction comul (R := R) b with
  | zero => simp only [map_zero, TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, linearEquiv_apply, tmul_zero, zero_tmul]
  | add s s' hs hs' => simp only [map_add, tmul_add, add_tmul, hs, hs']
  | tmul b₁ b₂ =>
    have ha : a = TensorProduct.lid R A (counit.rTensor A (comul a)) := by
      simp only [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
    have hc : c = TensorProduct.rid R A (counit.lTensor A (comul c)) := by
      simp only [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    conv_lhs => rw [ha, hc]
    induction comul (R := R) a with
    | zero => simp only [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul, map_zero,
        zero_mul, mul_zero, LinearEquiv.coe_coe, linearEquiv_apply, zero_tmul]
    | add s s' hs hs' => simp only [map_add, add_mul, mul_add, add_tmul, tmul_add, hs, hs']
    | tmul a₁ a₂ =>
      induction comul (R := R) c with
      | zero => simp only [map_zero, mul_zero, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
          Algebra.smul_mul_assoc, map_smul, smul_eq_mul, zero_mul, LinearEquiv.coe_coe,
          linearEquiv_apply, tensorTensorTensorComm_tmul, tmul_zero]
      | add s s' hs hs' => simp only [map_add, add_mul, mul_add, add_tmul, tmul_add, hs, hs']
      | tmul c₁ c₂ =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.mul_smul_comm,
            map_smul, smul_eq_mul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
            Algebra.smul_mul_assoc, LinearEquiv.coe_coe, linearEquiv_apply,
            tensorTensorTensorComm_tmul, TensorProduct.map_tmul, h_aS, LinearMap.convOne_apply,
            Algebra.algebraMap_self, RingHom.id_apply, p2_comul, dualDistrib_apply,
            LinearMap.mul'_apply]; ring

private theorem h_conv (f g h : D) (s : A ⊗[R] A) :
    LinearMap.mul' R R (TensorProduct.map (f * g).ofConv h.ofConv s) =
      (P3 ((f ⊗ₜ g) ⊗ₜ h)) (LinearMap.rTensor A (comul (R := R) (A := A)) s) := by
  induction s with
  | zero => simp only [map_zero, TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, linearEquiv_apply]
  | add s s' hs hs' => simp only [map_add, hs, hs']
  | tmul u v =>
    rw [LinearMap.rTensor_tmul, p3_tmul]
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.convMul_apply]
    congr 1

private theorem f_cmm (f g h : D) : counit (R := R) (f * g * h) = LinearMap.mul' R R
    (TensorProduct.map (counit ∘ₗ LinearMap.mulLeft R f) (counit ∘ₗ LinearMap.mulRight R h)
      (comul g)) := by
  have hR : ∀ x : D ⊗[R] D, LinearMap.mul' R R (TensorProduct.map (counit ∘ₗ LinearMap.mulLeft R f)
      (counit ∘ₗ LinearMap.mulRight R h) x) = (P2 x)
        (TensorProduct.lid R A (f.ofConv.rTensor A (comul 1)) ⊗ₜ
          TensorProduct.rid R A (h.ofConv.lTensor A (comul 1))) := by
    intro x
    induction x with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul ξ ξ' =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, LinearMap.mul'_apply, h_counit, LinearMap.convMul_apply,
        LinearEquiv.coe_coe, linearEquiv_apply, dualDistrib_apply]
      congr 1
      · induction comul (R := R) (1 : A) with
        | zero => simp only [map_zero]
        | add s s' hs hs' => simp only [map_add, hs, hs']
        | tmul u v => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
            LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
      · induction comul (R := R) (1 : A) with
        | zero => simp only [map_zero]
        | add s s' hs hs' => simp only [map_add, hs, hs']
        | tmul u v => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, mul_comm,
            LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_eq_mul]
  rw [hR, p2_comul, h_counit, LinearMap.convMul_apply, h_conv,
    WeakHopfAlgebra.rTensor_comul_comul_one]
  have key : ∀ s t : A ⊗[R] A, (P3 ((f ⊗ₜ g) ⊗ₜ h)) (s ⊗ₜ[R] (1 : A) *
      (TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] t)) = g.ofConv
        (TensorProduct.lid R A (f.ofConv.rTensor A s) *
          TensorProduct.rid R A (h.ofConv.lTensor A t)) := by
    intro s t
    induction s with
    | zero => simp only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, linearEquiv_apply, zero_tmul, zero_mul, map_zero]
    | add s s' hs hs' => simp only [add_tmul, add_mul, map_add, hs, hs']
    | tmul s₁ s₂ =>
      induction t with
      | zero => simp only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_coe, linearEquiv_apply, tmul_zero, map_zero, mul_zero,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      | add t t' ht ht' => simp only [tmul_add, map_add, mul_add, ht, ht']
      | tmul t₁ t₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
            LinearEquiv.coe_coe, linearEquiv_apply, TensorProduct.assoc_symm_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, dualDistrib_apply,
            LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.lTensor_tmul,
            TensorProduct.rid_tmul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul,
            smul_eq_mul]; ring
  exact key _ _

private theorem f_cmm' (f g h : D) : counit (R := R) (f * g * h) = LinearMap.mul' R R
    (TensorProduct.map (counit ∘ₗ LinearMap.mulRight R h) (counit ∘ₗ LinearMap.mulLeft R f)
      (comul g)) := by
  have hR : ∀ x : D ⊗[R] D, LinearMap.mul' R R (TensorProduct.map (counit ∘ₗ LinearMap.mulRight R h)
      (counit ∘ₗ LinearMap.mulLeft R f) x) = (P2 x)
        (TensorProduct.rid R A (h.ofConv.lTensor A (comul 1)) ⊗ₜ
          TensorProduct.lid R A (f.ofConv.rTensor A (comul 1))) := by
    intro x
    induction x with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul ξ ξ' =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, LinearMap.mul'_apply, h_counit, LinearMap.convMul_apply,
        LinearEquiv.coe_coe, linearEquiv_apply, dualDistrib_apply]
      congr 1
      · induction comul (R := R) (1 : A) with
        | zero => simp only [map_zero]
        | add s s' hs hs' => simp only [map_add, hs, hs']
        | tmul u v => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, mul_comm,
            LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_eq_mul]
      · induction comul (R := R) (1 : A) with
        | zero => simp only [map_zero]
        | add s s' hs hs' => simp only [map_add, hs, hs']
        | tmul u v => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
            LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
  rw [hR, p2_comul, h_counit, LinearMap.convMul_apply, h_conv,
    WeakHopfAlgebra.rTensor_comul_comul_one']
  have key : ∀ s t : A ⊗[R] A, (P3 ((f ⊗ₜ g) ⊗ₜ h))
      ((TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] t) * s ⊗ₜ[R] (1 : A)) = g.ofConv
        (TensorProduct.rid R A (h.ofConv.lTensor A t) *
          TensorProduct.lid R A (f.ofConv.rTensor A s)) := by
    intro s t
    induction s with
    | zero => simp only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, linearEquiv_apply, zero_tmul, mul_zero, map_zero]
    | add s s' hs hs' => simp only [add_tmul, mul_add, map_add, hs, hs']
    | tmul s₁ s₂ =>
      induction t with
      | zero => simp only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_coe, linearEquiv_apply, tmul_zero, map_zero, zero_mul,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Algebra.mul_smul_comm, smul_zero]
      | add t t' ht ht' => simp only [tmul_add, map_add, add_mul, ht, ht']
      | tmul t₁ t₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
            LinearEquiv.coe_coe, linearEquiv_apply, TensorProduct.assoc_symm_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, dualDistrib_apply,
            LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.rTensor_tmul,
            TensorProduct.lid_tmul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul,
            smul_eq_mul]; ring
  exact key _ _

private theorem f_Sl (φ : D) : LinearMap.mul' R D ((dualAntipode R A).lTensor D (comul φ)) =
    targetCounitalMap R D φ := by
  refine WithConv.ext (LinearMap.ext fun b => ?_)
  have hL : ∀ x : D ⊗[R] D, (LinearMap.mul' R D ((dualAntipode R A).lTensor D x)).ofConv b =
      (P2 x) ((antipode R (A := A)).lTensor A (comul b)) := by
    intro x
    induction x with
    | zero => simp only [map_zero, ofConv_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, ofConv_add, LinearMap.add_apply, hx, hy]
    | tmul ξ ξ' =>
      simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, LinearMap.convMul_apply]
      induction comul (R := R) b with
      | zero => simp only [map_zero, TensorProduct.map_tmul, LinearEquiv.coe_coe, linearEquiv_apply]
      | add s s' hs hs' => simp only [map_add, hs, hs']
      | tmul u v => simp only [TensorProduct.map_tmul, h_S, LinearMap.mul'_apply,
          LinearEquiv.coe_coe, linearEquiv_apply, LinearMap.lTensor_tmul, dualDistrib_apply]
  rw [hL, p2_comul', LinearMap.comp_apply, WeakHopfAlgebra.mul_antipode_lTensor_comul]
  simp only [targetCounitalMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.mulLeft_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [h_lid, p2_mul, p2_comul']
  have hb : b = TensorProduct.rid R A (counit.lTensor A (comul b)) := by
    simp only [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  conv_lhs => rw [hb]
  induction comul (R := R) (1 : A) with
  | zero => simp only [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul, zero_mul, map_zero,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, linearEquiv_apply, zero_tmul]
  | add s s' hs hs' => simp only [map_add, add_mul, add_tmul, hs, hs']
  | tmul s₁ s₂ =>
    induction comul (R := R) b with
    | zero => simp only [map_zero, zero_tmul, mul_zero, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, linearEquiv_apply, tmul_zero]
    | add t t' ht ht' => simp only [map_add, mul_add, add_tmul, tmul_add, ht, ht']
    | tmul t₁ t₂ =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.mul_smul_comm, mul_one,
          LinearMap.rTensor_tmul, map_smul, smul_eq_mul, TensorProduct.lid_tmul,
          TensorProduct.map_tmul, LinearEquiv.coe_coe, linearEquiv_apply,
          tensorTensorTensorComm_tmul, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mul'_apply, LinearMap.convOne_apply, Algebra.algebraMap_self,
          RingHom.id_apply, dualDistrib_apply]; ring

private theorem f_Sr (φ : D) : LinearMap.mul' R D ((dualAntipode R A).rTensor D (comul φ)) =
    sourceCounitalMap R D φ := by
  refine WithConv.ext (LinearMap.ext fun b => ?_)
  have hL : ∀ x : D ⊗[R] D, (LinearMap.mul' R D ((dualAntipode R A).rTensor D x)).ofConv b =
      (P2 x) ((antipode R (A := A)).rTensor A (comul b)) := by
    intro x
    induction x with
    | zero => simp only [map_zero, ofConv_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, ofConv_add, LinearMap.add_apply, hx, hy]
    | tmul ξ ξ' =>
      simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.convMul_apply]
      induction comul (R := R) b with
      | zero => simp only [map_zero, TensorProduct.map_tmul, LinearEquiv.coe_coe, linearEquiv_apply]
      | add s s' hs hs' => simp only [map_add, hs, hs']
      | tmul u v => simp only [TensorProduct.map_tmul, h_S, LinearMap.mul'_apply,
          LinearEquiv.coe_coe, linearEquiv_apply, LinearMap.rTensor_tmul, dualDistrib_apply]
  rw [hL, p2_comul', LinearMap.comp_apply, WeakHopfAlgebra.mul_antipode_rTensor_comul]
  simp only [sourceCounitalMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.mulRight_apply, TensorProduct.mk_apply]
  rw [h_rid, p2_mul, p2_comul']
  have hb : b = TensorProduct.lid R A (counit.rTensor A (comul b)) := by
    simp only [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  conv_lhs => rw [hb]
  induction comul (R := R) (1 : A) with
  | zero => simp only [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul, mul_zero, map_zero,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, linearEquiv_apply, tmul_zero]
  | add s s' hs hs' => simp only [map_add, mul_add, tmul_add, hs, hs']
  | tmul s₁ s₂ =>
    induction comul (R := R) b with
    | zero => simp only [map_zero, tmul_zero, zero_mul, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, linearEquiv_apply, zero_tmul]
    | add t t' ht ht' => simp only [map_add, add_mul, add_tmul, tmul_add, ht, ht']
    | tmul t₁ t₂ =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, tmul_smul,
          Algebra.smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_smul,
          LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_eq_mul, TensorProduct.map_tmul,
          LinearEquiv.coe_coe, linearEquiv_apply, tensorTensorTensorComm_tmul, dualDistrib_apply,
          LinearMap.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.mul'_apply]; ring

private theorem f_SmS (φ : D) : LinearMap.mul' R D (TensorProduct.map
    (LinearMap.mul' R D ∘ₗ (dualAntipode R A).rTensor D) (dualAntipode R A)
      ((comul (R := R) (A := D)).rTensor D (comul φ))) = dualAntipode R A φ := by
  refine WithConv.ext (LinearMap.ext fun b => ?_)
  have hL : ∀ X : (D ⊗[R] D) ⊗[R] D, (LinearMap.mul' R D (TensorProduct.map
      (LinearMap.mul' R D ∘ₗ (dualAntipode R A).rTensor D) (dualAntipode R A) X)).ofConv b =
      (P3 X) (TensorProduct.map ((antipode R (A := A)).rTensor A) (antipode R)
        ((comul (R := R) (A := A)).rTensor A (comul b))) := by
    intro X
    induction X with
    | zero => simp only [map_zero, ofConv_zero, LinearMap.zero_apply, LinearMap.map_rTensor]
    | add x y hx hy => simp only [map_add, ofConv_add, LinearMap.add_apply, hx, hy]
    | tmul x ξ'' =>
      induction x with
      | zero => simp only [zero_tmul, map_zero, ofConv_zero, LinearMap.zero_apply,
          LinearMap.map_rTensor]
      | add x y hx hy => simp only [add_tmul, map_add, ofConv_add, LinearMap.add_apply, hx, hy]
      | tmul ξ ξ' =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, LinearMap.convMul_apply]
        induction comul (R := R) b with
        | zero => simp only [map_zero, LinearEquiv.coe_coe, linearEquiv_apply]
        | add s s' hs hs' => simp only [map_add, hs, hs']
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
            p3_tmul, LinearMap.convMul_apply, h_S]
          congr 1
          induction comul (R := R) u with
          | zero => simp only [map_zero, LinearEquiv.coe_coe, linearEquiv_apply]
          | add s s' hs hs' => simp only [map_add, hs, hs']
          | tmul u₁ u₂ => simp only [TensorProduct.map_tmul, h_S, LinearMap.mul'_apply,
              LinearEquiv.coe_coe, linearEquiv_apply, LinearMap.rTensor_tmul, dualDistrib_apply]
  rw [hL, h_rT', LinearMap.comp_apply, p2_comul', LinearMap.comp_apply, h_S,
    ← WeakHopfAlgebra.antipode_mul_antipode (R := R) b]
  congr 1
  induction (comul (R := R) (A := A)).rTensor A (comul b) with
  | zero => simp only [map_zero]
  | add s s' hs hs' => simp only [map_add, hs, hs']
  | tmul x w =>
    induction x with
    | zero => simp only [zero_tmul, map_zero]
    | add s s' hs hs' => simp only [map_add, add_tmul, hs, hs']
    | tmul u v => simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        LinearMap.coe_comp, Function.comp_apply]


noncomputable instance instWeakHopfAlgebraDual : WeakHopfAlgebra R D where
  toCoalgebraStruct := dualCoalgebraStruct R A
  coassoc := f_coassoc
  rTensor_counit_comp_comul := f_rTc
  lTensor_counit_comp_comul := f_lTc
  comul_mul := f_comul_mul
  rTensor_comul_comul_one := f_rcc
  rTensor_comul_comul_one' := f_rcc'
  counit_mul_mul := f_cmm
  counit_mul_mul' := f_cmm'
  antipode := dualAntipode R A
  mul_antipode_lTensor_comul := f_Sl
  mul_antipode_rTensor_comul := f_Sr
  antipode_mul_antipode := f_SmS

end DualInstance

section DualWHA
variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]
  [Module.Free R A] [Module.Finite R A]

def IsDualIntegralPair (l : A) (lam : WithConv (Module.Dual R A)) : Prop :=
  IsLeftIntegral R l ∧ IsNonDegenerateElem R l ∧ IsLeftIntegral R lam ∧
    IsNonDegenerateFunctional R lam.ofConv ∧ dualHarpoonLeft lam.ofConv l = 1 ∧
      l ⇀ lam.ofConv = counit

def IsDistinguishedGroupLike (l : A) (lam α : WithConv (Module.Dual R A)) (a : A) : Prop :=
  IsDualIntegralPair l lam ∧ IsGroupLike R α ∧ IsGroupLike R a ∧
    antipode R l = dualHarpoonLeft α.ofConv l ∧ dualAntipode R A lam = toConv (a ⇀ lam.ofConv)

end DualWHA

end WeakHopfAlgebra
