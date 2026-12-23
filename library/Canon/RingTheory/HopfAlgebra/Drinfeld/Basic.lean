import Canon.RingTheory.HopfAlgebra.Drinfeld.EnvelopingComul
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.BialgCat.Basic
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Coalgebra.Convolution


noncomputable section

universe v u

open CategoryTheory Opposite TensorProduct

namespace HopfAlgebra

variable (R : Type u) [CommRing R]

/-- The Hopf algebra of functions on an affine group scheme `G` over `R`: its coordinate ring as
a commutative Hopf algebra, whose comultiplication, counit and antipode are the comorphisms of the
multiplication, the unit and the inversion of `G`.

See more: egno-tensor-categories p.113
Convention: `G` is an affine group scheme over a commutative ring, given as a group object in the opposite of commutative `R`-algebras. -/
@[implicit_reducible]
def FunctionAlgebra (G : Grp (CommAlgCat.{u} R)ᵒᵖ) : CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.of R G.X.unop

variable (A : Type v) [Ring A] [Bialgebra R A]

def dualComul [Module.Free R A] [Module.Finite R A] :
    WithConv (Module.Dual R A) →ₗ[R]
      WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A) :=
  TensorProduct.map (WithConv.linearEquiv R _).symm.toLinearMap
      (WithConv.linearEquiv R _).symm.toLinearMap ∘ₗ
    (TensorProduct.dualDistribEquiv R A A).symm.toLinearMap ∘ₗ
      (LinearMap.mul' R A).dualMap ∘ₗ (WithConv.linearEquiv R _).toLinearMap

def dualCounit : WithConv (Module.Dual R A) →ₗ[R] R :=
  Module.Dual.eval R A 1 ∘ₗ (WithConv.linearEquiv R _).toLinearMap

instance instCoalgebraStructDual [Module.Free R A] [Module.Finite R A] :
    CoalgebraStruct R (WithConv (Module.Dual R A)) where
  comul := dualComul R A
  counit := dualCounit R A

def dualAntipode {B : Type v} [Ring B] [HopfAlgebra R B] :
    WithConv (Module.Dual R B) →ₗ[R] WithConv (Module.Dual R B) :=
  (WithConv.linearEquiv R _).symm.toLinearMap ∘ₗ (antipode R (A := B)).dualMap ∘ₗ
    (WithConv.linearEquiv R _).toLinearMap

end HopfAlgebra

namespace Bialgebra

variable (R : Type u) [CommSemiring R] {A : Type v} [Semiring A] [Bialgebra R A]

def IsSkewAntipode (S' : A →ₗ[R] A) : Prop :=
  LinearMap.mul' R A ∘ₗ (_root_.TensorProduct.comm R A A).toLinearMap ∘ₗ S'.rTensor A ∘ₗ
      Coalgebra.comul = Algebra.linearMap R A ∘ₗ Coalgebra.counit ∧
    LinearMap.mul' R A ∘ₗ (_root_.TensorProduct.comm R A A).toLinearMap ∘ₗ S'.lTensor A ∘ₗ
      Coalgebra.comul = Algebra.linearMap R A ∘ₗ Coalgebra.counit

end Bialgebra

namespace UniversalEnvelopingAlgebra

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

instance instBialgebra : Bialgebra R (UniversalEnvelopingAlgebra R L) :=
  Bialgebra.ofAlgHom (comulAlgHom R L) (counitAlgHom R L)
    (hom_ext R <| LieHom.ext fun x => by
      simp only [comulAlgHom, primitiveLieHom, ι_apply, AlgHom.toLieHom_comp, LieHom.coe_comp,
        AlgHom.coe_toLieHom, AlgEquiv.coe_toAlgHom, Function.comp_apply, lift_ι_apply',
        LieHom.coe_mk, map_add, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, add_tmul,
        map_one, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul, tmul_add]
      abel)
    (hom_ext R <| LieHom.ext fun x => by
      simp only [counitAlgHom, comulAlgHom, primitiveLieHom, ι_apply, AlgHom.toLieHom_comp,
        LieHom.coe_comp, AlgHom.coe_toLieHom, Function.comp_apply, lift_ι_apply', LieHom.coe_mk,
        map_add, Algebra.TensorProduct.map_tmul, LieHom.coe_zero, Pi.zero_apply, AlgHom.coe_id,
        id_eq, zero_tmul, map_one, zero_add, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.lid_symm_apply])
    (hom_ext R <| LieHom.ext fun x => by
      simp only [counitAlgHom, comulAlgHom, primitiveLieHom, ι_apply, AlgHom.toLieHom_comp,
        LieHom.coe_comp, AlgHom.coe_toLieHom, Function.comp_apply, lift_ι_apply', LieHom.coe_mk,
        map_add, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one, LieHom.coe_zero,
        Pi.zero_apply, tmul_zero, add_zero, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.rid_symm_apply])

instance instIsCocomm : Coalgebra.IsCocomm R (UniversalEnvelopingAlgebra R L) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L)).toAlgHom.comp (comulAlgHom R L) =
        comulAlgHom R L :=
      hom_ext R <| LieHom.ext fun x => by
        simp only [comulAlgHom, AlgHom.toLieHom_comp, LieHom.coe_comp, AlgHom.coe_toLieHom,
          Function.comp_apply, lift_ι_apply, primitiveLieHom, LieHom.coe_mk, map_add,
          AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.comm_tmul]
        abel
    exact congr(($h).toLinearMap)

def antipodeLieHom : L →ₗ⁅R⁆ (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ where
  toFun x := MulOpposite.op (-ι R x)
  map_add' x y := MulOpposite.unop_injective <| by simp only [map_add, neg_add,
    MulOpposite.unop_op, MulOpposite.unop_add]
  map_smul' r x := MulOpposite.unop_injective <| by
    simp only [map_smul, ι_apply, MulOpposite.op_neg, MulOpposite.op_smul, MulOpposite.unop_neg,
      MulOpposite.unop_smul, MulOpposite.unop_op, RingHom.id_apply, smul_neg]
  map_lie' {x y} := MulOpposite.unop_injective <| by
    simp only [LieHom.map_lie, ι_apply, Ring.lie_def, neg_sub, MulOpposite.op_sub,
      MulOpposite.op_mul, MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.op_neg, mul_neg, neg_mul, neg_neg]

def antipode : UniversalEnvelopingAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R L :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (lift R (antipodeLieHom R L)).toLinearMap

private def mulOpLeft :
    (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ ⊗[R] UniversalEnvelopingAlgebra R L →ₗ[R]
      UniversalEnvelopingAlgebra R L :=
  LinearMap.mul' R _ ∘ₗ
    TensorProduct.map (MulOpposite.opLinearEquiv R).symm.toLinearMap LinearMap.id

private def mulOpRight :
    UniversalEnvelopingAlgebra R L ⊗[R] (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ →ₗ[R]
      UniversalEnvelopingAlgebra R L :=
  LinearMap.mul' R _ ∘ₗ
    TensorProduct.map LinearMap.id (MulOpposite.opLinearEquiv R).symm.toLinearMap

instance instHopfAlgebra : HopfAlgebra R (UniversalEnvelopingAlgebra R L) where
  antipode := antipode R L
  mul_antipode_rTensor_comul := by
    have hmul : ∀ (z : (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ ⊗[R] UniversalEnvelopingAlgebra R L)
        (x y : UniversalEnvelopingAlgebra R L),
        mulOpLeft R L (z * (MulOpposite.op x ⊗ₜ y)) = x * mulOpLeft R L z * y := by
      intro z x y
      induction z with
      | zero => simp only [zero_mul, map_zero, mul_zero]
      | tmul a b =>
        simp only [mulOpLeft, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.coe_comp,
          Function.comp_apply, map_tmul, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm,
          MulOpposite.unop_mul, MulOpposite.unop_op, LinearMap.id_coe, id_eq,
          LinearMap.mul'_apply, mul_assoc]
      | add a b ha hb => simp only [add_mul, map_add, ha, hb, mul_add]
    have hscal :
        ∀ (z w : (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ ⊗[R] UniversalEnvelopingAlgebra R L) (r : R),
          mulOpLeft R L z = algebraMap R _ r → mulOpLeft R L (z * w) = r • mulOpLeft R L w := by
      intro z w r hz
      induction w with
      | zero => simp only [mul_zero, map_zero, smul_zero]
      | tmul a b =>
        rw [← MulOpposite.op_unop a, hmul, hz, Algebra.algebraMap_eq_smul_one]
        simp only [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, mulOpLeft,
          MulOpposite.op_unop, LinearMap.coe_comp, Function.comp_apply, map_tmul,
          LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm, LinearMap.id_coe, id_eq,
          LinearMap.mul'_apply]
      | add a b ha hb => simp only [mul_add, map_add, ha, hb, smul_add]
    have key : ∀ a, mulOpLeft R L (Algebra.TensorProduct.map (lift R (antipodeLieHom R L))
        (AlgHom.id R _) (comulAlgHom R L a)) = algebraMap R _ (counitAlgHom R L a) := by
      intro a
      obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom R L t = a := by
        obtain ⟨t, rfl⟩ := Quotient.exists_rep a
        exact ⟨t, rfl⟩
      induction t using TensorAlgebra.induction with
      | algebraMap r =>
        simp only [mulOpLeft, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.map_tmul, MulOpposite.algebraMap_apply, AlgHom.coe_id, id_eq,
          LinearMap.coe_comp, Function.comp_apply, map_tmul, LinearEquiv.coe_coe,
          MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_op, LinearMap.id_coe,
          LinearMap.mul'_apply, mul_one, Algebra.algebraMap_self, RingHom.id_apply]
      | ι x =>
        rw [← ι_apply]
        simp only [mulOpLeft, antipodeLieHom, ι_apply, MulOpposite.op_neg, comulAlgHom,
          primitiveLieHom, lift_ι_apply', LieHom.coe_mk, map_add,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one, LinearMap.coe_comp,
          Function.comp_apply, map_tmul, LinearEquiv.coe_coe,
          MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_neg, MulOpposite.unop_op,
          LinearMap.id_coe, MulOpposite.unop_one, LinearMap.mul'_apply, mul_one, one_mul,
          neg_add_cancel, counitAlgHom, LieHom.coe_zero, Pi.zero_apply, map_zero]
      | mul a b ha hb =>
        rw [map_mul, map_mul, map_mul, hscal _ _ _ ha, hb, map_mul, Algebra.smul_def, map_mul]
      | add a b ha hb => simp only [map_add, ha, hb]
    have h : LinearMap.mul' R _ ∘ₗ (antipode R L).rTensor _ = mulOpLeft R L ∘ₗ
        (Algebra.TensorProduct.map (lift R (antipodeLieHom R L)) (AlgHom.id R _)).toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    ext a
    exact (LinearMap.congr_fun h (comulAlgHom R L a)).trans (key a)
  mul_antipode_lTensor_comul := by
    have hmul : ∀ (z : UniversalEnvelopingAlgebra R L ⊗[R] (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ)
        (x y : UniversalEnvelopingAlgebra R L),
        mulOpRight R L ((x ⊗ₜ MulOpposite.op y) * z) = x * mulOpRight R L z * y := by
      intro z x y
      induction z with
      | zero => simp only [mul_zero, map_zero, zero_mul]
      | tmul a b =>
        simp only [mulOpRight, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.coe_comp,
          Function.comp_apply, map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
          MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_mul, MulOpposite.unop_op,
          LinearMap.mul'_apply, mul_assoc]
      | add a b ha hb => simp only [mul_add, map_add, ha, hb, add_mul]
    have hscal :
        ∀ (w z : UniversalEnvelopingAlgebra R L ⊗[R] (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ) (r : R),
          mulOpRight R L z = algebraMap R _ r →
            mulOpRight R L (w * z) = r • mulOpRight R L w := by
      intro w z r hz
      induction w with
      | zero => simp only [zero_mul, map_zero, smul_zero]
      | tmul a b =>
        rw [← MulOpposite.op_unop b, hmul, hz, Algebra.algebraMap_eq_smul_one]
        simp only [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, mulOpRight,
          MulOpposite.op_unop, LinearMap.coe_comp, Function.comp_apply, map_tmul,
          LinearMap.id_coe, id_eq, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm,
          LinearMap.mul'_apply]
      | add a b ha hb => simp only [add_mul, map_add, ha, hb, smul_add]
    have key : ∀ a, mulOpRight R L (Algebra.TensorProduct.map (AlgHom.id R _)
        (lift R (antipodeLieHom R L)) (comulAlgHom R L a)) =
          algebraMap R _ (counitAlgHom R L a) := by
      intro a
      obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom R L t = a := by
        obtain ⟨t, rfl⟩ := Quotient.exists_rep a
        exact ⟨t, rfl⟩
      induction t using TensorAlgebra.induction with
      | algebraMap r =>
        simp only [mulOpRight, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.map_tmul, map_one, LinearMap.coe_comp, Function.comp_apply,
          map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
          MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_one, LinearMap.mul'_apply,
          mul_one, Algebra.algebraMap_self, RingHom.id_apply]
      | ι x =>
        rw [← ι_apply]
        simp only [mulOpRight, antipodeLieHom, ι_apply, MulOpposite.op_neg, comulAlgHom,
          primitiveLieHom, lift_ι_apply', LieHom.coe_mk, map_add,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one, LinearMap.coe_comp,
          Function.comp_apply, map_tmul, LinearMap.id_coe, LinearEquiv.coe_coe,
          MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_one, MulOpposite.unop_neg,
          MulOpposite.unop_op, LinearMap.mul'_apply, mul_one, mul_neg, one_mul, add_neg_cancel,
          counitAlgHom, LieHom.coe_zero, Pi.zero_apply, map_zero]
      | mul a b ha hb =>
        rw [map_mul, map_mul, map_mul, hscal _ _ _ hb, ha, map_mul, Algebra.smul_def, map_mul]
        exact Algebra.commutes _ _
      | add a b ha hb => simp only [map_add, ha, hb]
    have h : LinearMap.mul' R _ ∘ₗ (antipode R L).lTensor _ = mulOpRight R L ∘ₗ
        (Algebra.TensorProduct.map (AlgHom.id R _) (lift R (antipodeLieHom R L))).toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    ext a
    exact (LinearMap.congr_fun h (comulAlgHom R L a)).trans (key a)

end UniversalEnvelopingAlgebra

variable (R : Type u) [CommRing R]

abbrev QuantumSpace : Type (max u (v + 1)) := (AlgCat.{v} R)ᵒᵖ

abbrev QuantumSpace.spec (A : Type v) [Ring A] [Algebra R A] : QuantumSpace.{v} R :=
  op (AlgCat.of R A)

abbrev QuantumSemigroup : Type (max u (v + 1)) := (BialgCat.{v} R)ᵒᵖ

abbrev QuantumSemigroup.spec (A : Type v) [Ring A] [Bialgebra R A] : QuantumSemigroup.{v} R :=
  op (BialgCat.of R A)

abbrev QuantumSemigroup.toQuantumSpace : QuantumSemigroup.{v} R ⥤ QuantumSpace.{v} R :=
  (forget₂ (BialgCat.{v} R) (AlgCat.{v} R)).op

abbrev QuantumGroup : Type (max u (v + 1)) := (HopfAlgCat.{v} R)ᵒᵖ

abbrev QuantumGroup.spec (A : Type v) [Ring A] [HopfAlgebra R A] : QuantumGroup.{v} R :=
  op (HopfAlgCat.of R A)

abbrev QuantumGroup.toQuantumSemigroup : QuantumGroup.{v} R ⥤ QuantumSemigroup.{v} R :=
  (forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R)).op
