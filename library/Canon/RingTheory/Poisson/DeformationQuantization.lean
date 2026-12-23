import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

universe u v w

open TensorProduct PowerSeries

structure PoissonAlgebra (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] where
  bracket : A →ₗ[R] A →ₗ[R] A
  bracket_self (a : A) : bracket a a = 0
  jacobi (a b c : A) :
    bracket a (bracket b c) = bracket (bracket a b) c + bracket b (bracket a c)
  leibniz (a b c : A) : bracket a (b * c) = bracket a b * c + b * bracket a c

namespace PoissonAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

def tensorBracket (P : PoissonAlgebra R A) : A ⊗[R] A →ₗ[R] A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  TensorProduct.curry <|
    (TensorProduct.map (LinearMap.mul' R A) (TensorProduct.lift P.bracket) +
        TensorProduct.map (TensorProduct.lift P.bracket) (LinearMap.mul' R A)) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap

end PoissonAlgebra

structure PoissonHopfAlgebra (R : Type u) (A : Type v) [CommRing R] [CommRing A]
    [HopfAlgebra R A] extends PoissonAlgebra R A where
  comul_bracket (a b : A) :
    Coalgebra.comul (R := R) (bracket a b) =
      toPoissonAlgebra.tensorBracket (Coalgebra.comul a) (Coalgebra.comul b)

structure CoPoissonHopfAlgebra (R : Type u) (B : Type v) [CommRing R] [Ring B] [HopfAlgebra R B]
    [Coalgebra.IsCocomm R B] where
  cobracket : B →ₗ[R] B ⊗[R] B
  comm_comp_cobracket : (TensorProduct.comm R B B).toLinearMap ∘ₗ cobracket = -cobracket
  coJacobi : cobracket.lTensor B ∘ₗ cobracket =
    (TensorProduct.assoc R B B B).toLinearMap ∘ₗ cobracket.rTensor B ∘ₗ cobracket +
      (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
        (TensorProduct.comm R B B).toLinearMap.rTensor B ∘ₗ
          (TensorProduct.assoc R B B B).symm.toLinearMap ∘ₗ cobracket.lTensor B ∘ₗ cobracket
  coLeibniz : (Coalgebra.comul (R := R) (A := B)).lTensor B ∘ₗ cobracket =
    (TensorProduct.assoc R B B B).toLinearMap ∘ₗ cobracket.rTensor B ∘ₗ Coalgebra.comul +
      (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
        (TensorProduct.comm R B B).toLinearMap.rTensor B ∘ₗ
          (TensorProduct.assoc R B B B).symm.toLinearMap ∘ₗ cobracket.lTensor B ∘ₗ
            Coalgebra.comul
  cobracket_mul (a b : B) :
    cobracket (a * b) = Coalgebra.comul (R := R) a * cobracket b +
      cobracket a * Coalgebra.comul (R := R) b

structure DeformationQuantization (k : Type u) (A₀ : Type v) (A : Type w) [CommRing k]
    [CommRing A₀] [Algebra k A₀] [Ring A] [Algebra k⟦X⟧ A] where
  reduction : A →+* A₀
  reduction_algebraMap (f : k⟦X⟧) :
    reduction (algebraMap k⟦X⟧ A f) = algebraMap k A₀ (constantCoeff f)
  reduction_surjective : Function.Surjective reduction
  reduction_eq_zero_iff (a : A) : reduction a = 0 ↔ ∃ b : A, a = (X : k⟦X⟧) • b
  topologicallyFree : Nonempty (A ≃ₗ[k⟦X⟧] A₀⟦X⟧)

namespace DeformationQuantization

variable {k : Type u} {A₀ : Type v} {A : Type w} [CommRing k] [CommRing A₀] [Algebra k A₀]
  [Ring A] [Algebra k⟦X⟧ A]

def InducesBracket (Q : DeformationQuantization k A₀ A) (P : PoissonAlgebra k A₀) : Prop :=
  ∀ a b c : A, a * b - b * a = (X : k⟦X⟧) • c →
    P.bracket (Q.reduction a) (Q.reduction b) = Q.reduction c

end DeformationQuantization
