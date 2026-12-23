import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Canon.RingTheory.Bialgebra.Coquasitriangular
import Mathlib.Algebra.Algebra.Operations
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Basic


open CategoryTheory MonoidalCategory TensorProduct Coalgebra CategoryTheory.HasRightDual

universe u v w

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]

structure IsQuasitriangular (R : H ⊗[k] H) : Prop where
  isUnit : IsUnit R
  comul_op (h : H) : TensorProduct.comm k H H (comul h) * R = R * comul h
  comul_left : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) R =
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k H) R *
      Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k H) R
  comul_right : (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := H) (C := H)
      (D := H)).symm (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) R) =
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k H) R *
      Algebra.TensorProduct.includeLeft (S := k) R

structure IsCotriangular (r : H →ₗ[k] H →ₗ[k] k) : Prop extends IsCoquasitriangular r where
  cotriangular (h g : H) : LinearMap.mul' k k (map (lift r)
      (lift r ∘ₗ (TensorProduct.comm k H H).toLinearMap)
      (tensorTensorTensorComm k H H H H (comul h ⊗ₜ comul g))) = counit h * counit g

structure IsDualTwist (σ : H ⊗[k] H →ₗ[k] k) : Prop where
  isUnit : IsUnit (WithConv.toConv σ)
  cocycle (x y z : H) : LinearMap.mul' k k
      (map (σ ∘ₗ (TensorProduct.mk k H H).flip z ∘ₗ LinearMap.mul' k H) σ
        (tensorTensorTensorComm k H H H H (comul x ⊗ₜ comul y))) =
    LinearMap.mul' k k (map (σ ∘ₗ TensorProduct.mk k H H x ∘ₗ LinearMap.mul' k H) σ
      (tensorTensorTensorComm k H H H H (comul y ⊗ₜ comul z)))
  apply_one_tmul (x : H) : σ (1 ⊗ₜ x) = counit x
  apply_tmul_one (x : H) : σ (x ⊗ₜ 1) = counit x

def drinfeldElement (R : H ⊗[k] H) : H :=
  LinearMap.mul' k H (map (antipode k) LinearMap.id (TensorProduct.comm k H H R))

structure IsRibbon (R : H ⊗[k] H) (v : H) : Prop where
  isQuasitriangular : IsQuasitriangular R
  isUnit : IsUnit v
  commute (x : H) : Commute v x
  comul_mul : comul v * (TensorProduct.comm k H H R * R) = v ⊗ₜ v
  antipode_eq : antipode k v = v
  mul_self : v * v = drinfeldElement R * antipode k (drinfeldElement R)
  counit_eq_one : counit v = (1 : k)

end HopfAlgebra

namespace CategoryTheory

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

open MonObj in
/-- `A`, with the map `ι : X ⟶ A`, is the **quantum symmetric algebra** `S_q X` of an object `X` of
a braided monoidal category: the tensor algebra of `X` with the relations `c = id`, where `c` is the
braiding of `X` with itself. It is described by its universal property: a map of algebras `A ⟶ B` is
the same as a map `j : X ⟶ B` for which the products of two generators do not change under `c`. This
determines `A` up to an isomorphism.

The source works in a braided multitensor category and takes the quotient of the tensor algebra by
an ideal; the universal property makes sense in every braided monoidal category. If `c - id` is
invertible on `X ⊗ X`, then the products of two generators vanish and `A = 1 ⊕ X`.

See more: standard; egno-tensor-categories p.227; egno-tensor-categories p.228
Convention: some authors call the Nichols algebra of `X` its quantum symmetric algebra; that is another algebra in general, `NicholsAlgebra`, and is not meant here. -/
structure IsQuantumSymmetricAlgebra {X A : C} [MonObj A] (ι : X ⟶ A) : Prop where
  comm : (β_ X X).hom ≫ (ι ⊗ₘ ι) ≫ μ = (ι ⊗ₘ ι) ≫ μ
  universal (B : C) [MonObj B] (j : X ⟶ B) : (β_ X X).hom ≫ (j ⊗ₘ j) ≫ μ = (j ⊗ₘ j) ≫ μ →
    ∃! f : A ⟶ B, IsMonHom f ∧ ι ≫ f = j

variable (k : Type w) [Field k] [CharZero k] [Preadditive C] [Linear (PowerSeries k) C]

def IsDrinfeldCoboundary (b : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X) : Prop :=
  ∀ (X Y : C) (M : End (X ⊗ Y)), M = (β_ X Y).hom ≫ (β_ Y X).hom - 𝟙 (X ⊗ Y) →
    M ∈ Ideal.span {(PowerSeries.X : PowerSeries k)} •
      (⊤ : Submodule (PowerSeries k) (End (X ⊗ Y))) ∧
    ∃ q : End (X ⊗ Y), b X Y = q ≫ (β_ X Y).hom ∧ ∀ n : ℕ,
      q - ∑ j ∈ Finset.range n, PowerSeries.C ((-1) ^ j * j.centralBinom / 4 ^ j : k) • M ^ j ∈
        Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n •
          (⊤ : Submodule (PowerSeries k) (End (X ⊗ Y)))

end Braided

end CategoryTheory
