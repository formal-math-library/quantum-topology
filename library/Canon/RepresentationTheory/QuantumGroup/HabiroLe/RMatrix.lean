import Canon.RepresentationTheory.QuantumGroup.HabiroLe.BraidAction
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Expand

noncomputable section
open PowerSeries TensorProduct

def SqrtPowerSeries (k : Type*) [Field k] : Type _ := PowerSeries k

instance (k : Type*) [Field k] : CommRing (SqrtPowerSeries k) :=
  inferInstanceAs (CommRing (PowerSeries k))

instance (k : Type*) [Field k] : Algebra (PowerSeries k) (SqrtPowerSeries k) :=
  RingHom.toAlgebra
    (show PowerSeries k →+* SqrtPowerSeries k from (expand 2 two_ne_zero).toRingHom)

def SqrtPowerSeries.sqrtH (k : Type*) [Field k] : SqrtPowerSeries k := (X : PowerSeries k)

abbrev SqrtHExtension (k : Type*) [Field k] (V : Type*) [AddCommGroup V]
    [Module (PowerSeries k) V] : Type _ :=
  AdicCompletion (Ideal.span {SqrtPowerSeries.sqrtH k}) (SqrtPowerSeries k ⊗[PowerSeries k] V)

def LinearMap.sqrtHExtension {k : Type*} [Field k] {V W : Type*} [AddCommGroup V]
    [Module (PowerSeries k) V] [AddCommGroup W] [Module (PowerSeries k) W]
    (f : V →ₗ[PowerSeries k] W) : SqrtHExtension k V →ₗ[SqrtPowerSeries k] SqrtHExtension k W :=
  (AdicCompletion.map _ (f.baseChange (SqrtPowerSeries k))).restrictScalars _

def PowerSeries.hExp {A : Type*} [CommRing A] [Algebra ℂ A] (a : A) : PowerSeries A :=
  rescale a (map (algebraMap ℂ A) (exp ℂ))

def PowerSeries.expUnit (c : ℂ) : (PowerSeries ℂ)ˣ :=
  Units.mkOfMulEqOne (hExp c) (hExp (-c)) <| by
    simp only [hExp, Algebra.algebraMap_self, map_id, id_eq]
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]
    simp only [RingHom.coe_comp, Function.comp_apply, constantCoeff_exp, map_one]

namespace QuantumGroup
variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing ι ℂ M N} [P.IsRootSystem]
  (B : P.InvariantForm) (b : P.Base)

local notation "𝕊" => SymmetricAlgebra ℂ N
local notation "𝔦" => SymmetricAlgebra.ι ℂ N
def halfSqNorm (x : M) : ℂ := B.form x x / 2

def InvariantForm.IsNormalised : Prop :=
  (∀ i, halfSqNorm B (P.root i) ∈ ({1, 2, 3} : Set ℂ)) ∧ ∃ i, halfSqNorm B (P.root i) = 1

def cartanTensor : 𝕊 ⊗[ℂ] 𝕊 :=
  ∑ i : b.support, (halfSqNorm B (P.root i))⁻¹ •
    (𝔦 (B.cartanElement (P.root i)) ⊗ₜ 𝔦 (B.dualCartanElement b i))

def cartanPart : PowerSeries (𝕊 ⊗[ℂ] 𝕊) := hExp ((2 : ℂ)⁻¹ • cartanTensor B b)

def cartanK (x : M) : PowerSeries 𝕊 := hExp ((2 : ℂ)⁻¹ • 𝔦 (B.cartanElement x))

def rZero : PowerSeries 𝕊 :=
  cartanK B (-(2 : ℂ) • b.weylVector) *
    map (Algebra.TensorProduct.lmul' ℂ).toRingHom (hExp (-(2 : ℂ)⁻¹ • cartanTensor B b))

end QuantumGroup
