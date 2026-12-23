import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.TensorProduct.Maps


noncomputable section

open TensorProduct PowerSeries

universe u

namespace AlgebraicGeometry

structure CurveCoordinate (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] where
  coord : R
  deriv : Derivation k R R
  deriv_coord : deriv coord = 1
  eq_smul_deriv (ξ : Derivation k R R) : ξ = ξ coord • deriv

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (c : CurveCoordinate k R)

structure DAlgebra (A : Type u) [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A] where
  conn : Derivation k A A
  conn_algebraMap (r : R) : conn (algebraMap R A r) = algebraMap R A (c.deriv r)

namespace DAlgebra

variable {c} {A : Type u} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]

variable (c) (V : Type u) [CommRing V] [Algebra k V]

def twist (ρ : Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Derivation k V V) : DAlgebra c (R ⊗[k] V) where
  conn := Derivation.mk'
    (c.deriv.toLinearMap.rTensor V + (ρ (-d⁄dX k)).toLinearMap.lTensor R) fun a b => by
    induction a using TensorProduct.induction_on with
    | zero =>
      simp only [map_neg, Derivation.coe_neg_linearMap, LinearMap.lTensor_neg, zero_mul,
        LinearMap.add_apply, map_zero, LinearMap.neg_apply, add_zero, smul_eq_mul,
        mul_zero]
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
    | tmul r v =>
      induction b using TensorProduct.induction_on with
      | zero =>
        simp only [map_neg, Derivation.coe_neg_linearMap, LinearMap.lTensor_neg, mul_zero,
          LinearMap.add_apply, map_zero, LinearMap.neg_apply, add_zero, smul_eq_mul,
          LinearMap.rTensor_tmul, Derivation.coeFn_coe, LinearMap.lTensor_tmul, zero_mul]
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', smul_add, add_smul]; abel
      | tmul r' v' =>
        simp only [LinearMap.add_apply, Algebra.TensorProduct.tmul_mul_tmul,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Derivation.coeFn_coe,
          Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul, TensorProduct.tmul_add,
          mul_add]
        rw [mul_comm v' v, mul_comm r' r]
        abel
  conn_algebraMap r := by
    simp only [map_neg, Derivation.coe_neg_linearMap, LinearMap.lTensor_neg,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Derivation.coe_mk', LinearMap.add_apply, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
      LinearMap.neg_apply, LinearMap.lTensor_tmul, Derivation.map_one_eq_zero, tmul_zero,
      neg_zero, add_zero]

variable {c V}

def IsHorizontalQuotient (D : DAlgebra c A) (H : Type u) [CommRing H] [Algebra k H]
    (θ : A →ₐ[R] R ⊗[k] H) : Prop :=
  (∀ a, θ (D.conn a) = (twist c H 0).conn (θ a)) ∧
    ∀ (C : Type u) [CommRing C] [Algebra k C] (φ : A →ₐ[R] R ⊗[k] C),
      (∀ a, φ (D.conn a) = (twist c C 0).conn (φ a)) →
        ∃! f : H →ₐ[k] C, (Algebra.TensorProduct.map (AlgHom.id R R) f).comp θ = φ

end DAlgebra

end AlgebraicGeometry

namespace Submodule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def modificationAt (𝔪 : Ideal R) [𝔪.IsMaximal] (M : Submodule R V) : Submodule R V :=
  ⨅ a ∈ 𝔪, M.comap (LinearMap.lsmul R V a)

end Submodule
